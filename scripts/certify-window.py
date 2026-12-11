#!/usr/bin/env python3
"""Generate and kernel-check rank proofs for Appendix Г.2. Requires Lake and Python 3."""
import argparse
import concurrent.futures
import fcntl
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "verification/window-cells.jsonl"


def lean_option(value):
    return "none" if value is None else f"(some {value})"


def rank_source(k, cells):
    lines = ["import Tau4Covering.KernelReplay", "open Tau4Covering.Newton Tau4Covering.WindowPoly",
             "set_option Elab.async false", "set_option maxHeartbeats 32000000",
             "set_option maxRecDepth 262144", ""]
    row_names = []
    literals = []
    for i, (start, width, cut, mask) in enumerate(cells):
        width, cut = lean_option(width), lean_option(cut)
        cell = f"⟨{start},{width},{cut},{mask}⟩"
        literals.append(cell)
        tests = f"(checks {k} {mask} {cut})"
        proofs = []
        for j in range(36):
            name = f"test_{i}_{j}"
            proofs.append(name)
            lines.append(f"private theorem {name} : checkPolynomial ({tests}[{j}]!) "
                         f"{k-1} {start-3*k} {width}=true := by decide +kernel")
        row_names.append(f"cell_{i}")
        lines.extend([f"private theorem cell_{i} : checkCell {k} ({cell} : Cell)=true := by",
                      "  apply cell_of_each _ _ (by decide)",
                      "  exact ⟨" + ",".join(proofs + ["trivial"]) + "⟩"])
    lines.extend([f"theorem certified_{k} : checkChain {k} {47*k//10-k} (cellsFor {k})=true := by",
                  f"  change checkChain {k} _ [{','.join(literals)}]=true",
                  "  simp only [checkChain," + ",".join(row_names) + "]", "  decide"])
    return "\n".join(lines) + "\n"


def range_source(first, last):
    lines = [f"import Certified{k}" for k in range(first, last + 1)]
    lines.extend(["import Tau4Covering.RankConclusion", "open Tau4Covering Tau4Covering.WindowPoly",
                  "set_option maxRecDepth 262144", "set_option Elab.async false", ""])
    tail = "trivial"
    for k in range(last, first - 1, -1):
        name = f"range_{k}_{last}"
        lines.append(f"theorem {name} : CertifiedRange {k} {last-k+1} := ⟨certified_{k},{tail}⟩")
        tail = name
    if first == last:
        lines.extend(["", f"theorem extremal_rank_{first} {{n : ℕ}} (hn : 3*{first}-2≤n)",
                      f"    (c : Config (Fin n) {first}) (F : Family (Fin n))",
                      f"    (sz : (F : Set (Finset (Fin n))).Sized {first})",
                      "    (hi : (F : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast F 4) :",
                      "    F.card≤c.family.card ∧ (F.card=c.family.card ↔ IsCopy F c.family) :=",
                      f"  extremal_between {tail} (by decide) (by decide) (by decide) hn c F sz hi cov"])
    if first == 100 and last == 999:
        lines.extend(["", "theorem extremal_from_100 : ExtremalFrom 100 :=",
                      "  from_certified_range range_100_999"])
    return "\n".join(lines) + "\n"


def witnesses():
    rows = {}
    for line in TABLE.read_text().splitlines():
        row = json.loads(line)
        k, cells = row["k"], row["cells"]
        if k in rows or not cells or cells[-1][1] is not None:
            raise ValueError(f"duplicate rank or missing infinite interval at {k}")
        expected = 47*k//10-k
        for i, (start, width, cut, mask) in enumerate(cells):
            if start != expected or start < 3*k or not isinstance(mask, int) or mask < 0:
                raise ValueError(f"invalid interval at {k}, {i}")
            if cut is not None and not 0 <= cut <= k-3:
                raise ValueError(f"invalid cut at {k}, {i}")
            if width is None:
                if i != len(cells)-1:
                    raise ValueError(f"early infinite interval at {k}, {i}")
            elif width >= 0:
                expected += width+1
            else:
                raise ValueError(f"negative width at {k}, {i}")
        rows[k] = cells
    if set(rows) != set(range(100, 1000)):
        raise ValueError("the witness file must cover exactly the ranks 100 through 999")
    return rows


def fingerprint():
    digest = hashlib.sha256()
    files = set()
    pending = ["Tau4Covering.RankConclusion"]
    while pending:
        module = pending.pop()
        source = ROOT / (module.replace(".", "/") + ".lean")
        if source in files:
            continue
        files.add(source)
        pending.extend(re.findall(r"^(?:public )?import (Tau4Covering(?:\.\w+)*)\s*$",
                                  source.read_text(), re.MULTILINE))
    for path in [Path(__file__).resolve(), TABLE, ROOT / "lean-toolchain", ROOT / "lake-manifest.json",
                 ROOT / "lakefile.toml", *sorted(files)]:
        digest.update(str(path.relative_to(ROOT)).encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def write_source(path, content):
    with tempfile.NamedTemporaryFile(dir=path.parent, mode="w", encoding="utf-8", delete=False) as out:
        out.write(content)
    Path(out.name).replace(path)


def compile_module(path, lean, env):
    obj = path.with_suffix(".olean")
    with path.with_suffix(".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if obj.is_file():
            return
        with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
            candidate = Path(tmp) / obj.name
            log = path.with_suffix(".log")
            with log.open("w") as out:
                result = subprocess.run([lean, "-j1", "-s", "16384", "-M", "10000", "-R",
                                         str(path.parent), "-o", str(candidate), str(path)],
                                        env=env, cwd=ROOT, stdout=out, stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError(f"{path.stem} failed, see {log}")
            candidate.replace(obj)
            print(f"kernel accepted {path.stem}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=100)
    parser.add_argument("--last", type=int, default=999)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--emit-only", action="store_true")
    args = parser.parse_args()
    if not 100 <= args.first <= args.last <= 999 or args.jobs < 1:
        parser.error("require 100 <= first <= last <= 999 and at least one job")
    rows = witnesses()
    dest = ROOT / ".lake/window-kernel" / fingerprint()
    dest.mkdir(parents=True, exist_ok=True)
    ranks = []
    for k in range(args.first, args.last+1):
        src = dest / f"Certified{k}.lean"
        write_source(src, rank_source(k, rows[k]))
        ranks.append(src)
    aggregate = dest / f"Range{args.first}_{args.last}.lean"
    write_source(aggregate, range_source(args.first, args.last))
    print(dest, flush=True)
    if args.emit_only:
        return
    subprocess.run(["lake", "build", "Tau4Covering.RankConclusion"], cwd=ROOT, check=True)
    def lake_env(key):
        return subprocess.check_output(["lake", "env", "printenv", key], text=True, cwd=ROOT).strip()
    env = dict(os.environ, PATH=lake_env("PATH"), LEAN_PATH=str(dest)+os.pathsep+lake_env("LEAN_PATH"))
    lean = shutil.which("lean", path=env["PATH"])
    if not lean:
        raise RuntimeError("Lean missing from the Lake environment")
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(lambda p: compile_module(p, lean, env), reversed(ranks)))
    compile_module(aggregate, lean, env)


if __name__ == "__main__":
    main()
