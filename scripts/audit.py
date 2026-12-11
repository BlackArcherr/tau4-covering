"""Check that the paper links and axiom inspections refer to the current source."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
outputs = root / ".lake/build"
allowed = {"Classical.choice", "propext", "Quot.sound"}
roots = set()
reports = ("", "-supplement", "-paper")


def require(ok, message):
    if not ok:
        sys.exit(message)


for suffix in reports:
    spec = (root / f"scripts/inspect{suffix}.lean").read_text()
    expected = set(re.findall(r"^#print axioms (\S+)$", spec, re.M))
    report = (outputs / f"statement{suffix}.txt").read_text()
    seen = set()
    for name, items in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", report):
        extra = set(items.split(", ")) - allowed
        require(not extra, f"Unexpected axioms for {name}: {extra}")
        seen.add(name)
    require(expected and seen == expected, f"Inspection mismatch: {expected ^ seen}")
    if suffix != "-paper":
        group = suffix.lstrip("-") or "proofs"
        script = (root / f"scripts/export-{group}.sh").read_text()
        exports = set(re.findall(r"^  (Tau4Covering\.[\w.]+) ", script, re.M))
        require(exports == expected, f"Export mismatch for {group}: {exports ^ expected}")
    roots.update(seen)

sources = set((root / "Tau4Covering").glob("*.lean"))
pending = [root / "Tau4Covering.lean", root / "Tau4Appendices.lean"]
visited = set()
while pending:
    source = pending.pop()
    if source in visited:
        continue
    visited.add(source)
    text = source.read_text()
    for imp in re.findall(r"^(?:public )?import (Tau4Covering\.\w+)$", text, re.M):
        pending.append(root / (imp.replace(".", "/") + ".lean"))
    forbidden = re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom)\b", text)
    require(not forbidden, f"Check proof source {source.name}: {forbidden}")
require(not sources - visited, f"Missing imports: {sources - visited}")

tex = (root / "paper/main.tex").read_text()
anchors = re.findall(r"\\(?:checked|src){(\w+)}{([\w.]+)}{(\d+)}", tex)
require(anchors, "No theorem links found")
for module, name, number in anchors:
    target = root / f"Tau4Covering/{module}.lean"
    source = target.read_text().splitlines()[int(number)-1]
    require("Tau4Covering." + name in roots, f"Unchecked result: {name}")
    require(re.search(r"\btheorem (?:\w+\.)?" + re.escape(name.split(".")[-1]) + r"\b", source),
            f"Stale link: {module}.lean:{number} ({name})")
print(f"{len(sources)} modules imported, {len(roots)} declarations audited, {len(anchors)} Lean links checked.")
