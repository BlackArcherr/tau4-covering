"""Emit ordinary Lean input checks and propositional resolution derivations."""
from pathlib import Path
from tempfile import NamedTemporaryFile

from .resolution import Resolution


def write_source(path: Path, text: str):
    if path.exists() and path.read_text() == text:
        return
    with NamedTemporaryFile(dir=path.parent, mode="w", encoding="utf-8", delete=False) as out:
        out.write(text)
    Path(out.name).replace(path)


def emit_case(dest: Path, case: int, graph: Resolution, keys, rows):
    prefix = f"Nine{case}"
    dependencies = {}
    base = prefix + "Base"
    names = prefix + "Names"

    def write(name, deps, pieces):
        write_source(dest / (name + ".lean"), "".join(pieces))
        dependencies[name] = deps

    def bits(i):
        return f"⟨{graph.positive[i]:#x}, {graph.negative[i]:#x}⟩"

    root_header = ("open Tau4Covering.Resolution\nnamespace " + prefix
                   + "\nset_option Elab.async false\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n")
    finish = f"end {prefix}\n"
    buf = ["import Tau4Covering.Resolution\n", root_header]
    pages = []
    for i in range(1, graph.base_count+1, 64):
        page = f"page{(i-1)//64}"
        pages.append(page)
        entries = ("  " + bits(j) for j in range(i, min(i+64, graph.base_count+1)))
        buf.append(f"private def {page} : Array Bits := #[\n" + ",\n".join(entries) + "]\n")
    buf.append("def table : Array (Array Bits) := #[" + ", ".join(pages) + "]\n")
    buf.append(f"abbrev Base := Prem table {graph.base_count}\n")
    for j in graph.used:
        if j > graph.base_count:
            break
        buf.append(f"theorem c{j} : Entails Base {bits(j)} := input (i := {j-1}) (by decide) (by rfl)\n")
    buf.append(finish)
    write(base, [], buf)

    derived = [i for i in graph.used if i > graph.base_count]
    previous = base
    write("DeriveRows", [], [Path(__file__).with_name("DeriveRows.lean").read_text()])
    batch = 12000
    for offset in range(0, len(derived), batch):
        name = f"{prefix}Proof{offset//batch:04d}"
        chunk = derived[offset:offset+batch]
        buf = [f"import {previous}\nimport DeriveRows\n", root_header,
               'set_option maxHeartbeats 0\nderive_rows "\n']
        for j in chunk:
            head, ops = graph.chains[j]
            hints = " ".join(f"{parent} {tag}" for parent, tag in ops)
            buf.append(f"{j} {graph.positive[j]} {graph.negative[j]} {head} {hints}\n")
        buf.append('"\n')
        if chunk[-1] == graph.last:
            buf.append(f"theorem impossible (a : ℕ → Bool) : ¬ Base a := false_of_empty c{graph.last} a\n")
        buf.append(finish)
        write(name, [previous, "DeriveRows"], buf)
        previous = name
    terminal = previous

    imports = "open Tau4Covering Tau4Covering.Nine Tau4Covering.Resolution\n"
    options = "set_option Elab.async false\nset_option maxHeartbeats 32000000\nset_option maxRecDepth 262144\n"
    buf = [f"import {base}\nimport Tau4Covering.ResolutionInput\n", imports, f"namespace {prefix}\n", options]
    for mask in sorted({mask for _, *ls in keys for mask in ls}):
        pts = ",".join(str(i) for i in range(9) if mask & (1 << i))
        buf.append(f"private def edge{mask} : Edge := {{{pts}}}\n")
    pages = []
    for offset in range(0, len(keys), 32):
        page = f"keyPage{offset//32}"
        pages.append(page)
        entries = ("  ([" + ",".join(f"edge{m}" for m in ls) + f"],{n})" for n, *ls in keys[offset:offset+32])
        buf.append(f"private def {page} : Array Key := #[\n" + ",\n".join(entries) + "]\n")
    buf.append("private def keyPages : Array (Array Key) := #[" + ",".join(pages) + "]\n")
    buf.append("def nameFor (i : ℕ) : Key := keyPages[i/32]![i%32]!\n")
    buf.append(f"theorem rowCount : (raw {case}).length={len(rows)} := by decide +kernel\n")
    buf.append(finish)
    write(names, [base], buf)

    shards = []
    for o in range(0, len(rows), 64):
        n = min(64, len(rows)-o)
        name = f"{prefix}Input{o//64:03d}"
        shards.append((name, o, n))
        buf = [f"import {names}\n", imports, f"namespace {prefix}\n", options]
        entries = ("  [" + ",".join(f"({abs(v)-1},{str(v>0).lower()})" for v in row) + "]" for row in rows[o:o+n])
        buf.append("private def rows : InputRows := [\n" + ",\n".join(entries) + "]\n")
        buf.append(f"private theorem verified : localCheck {case} {o} {n} nameFor table rows=true := by decide +kernel\n")
        buf.append(f"theorem input{o} (F : Family Point) (sat : ∀ c ∈ raw {case},valid F c) {{j : ℕ}} "
                   f"(lo : {o}≤j) (hi : j<{o+n}) : Holds (fun i => value F (nameFor i)) (getBits table j) :=\n"
                   f"  local_sound nameFor table rows (by rw [rowCount] <;> decide) verified F sat lo hi\n")
        buf.append(finish)
        write(name, [names], buf)

    buf = [*(f"import {name}\n" for name, _, _ in shards), imports, f"namespace {prefix}\n",
           f"theorem satisfiesTable (F : Family Point) (sat : ∀ c ∈ raw {case},valid F c) : "
           "Base (fun i => value F (nameFor i)) := by\n  intro j hj\n"]

    def branches(group, indent):
        pad = " " * indent
        if len(group) == 1:
            _, offset, _ = group[0]
            buf.append(pad + f"exact input{offset} F sat (by omega) (by omega)\n")
            return
        split = len(group)//2
        pivot = group[split][1]
        buf.append(pad + f"by_cases cut{pivot} : j<{pivot}\n" + pad + "·\n")
        branches(group[:split], indent+2)
        buf.append(pad + "·\n")
        branches(group[split:], indent+2)

    branches(shards, 2)
    buf.append(finish)
    bridge = prefix + "Bridge"
    write(bridge, [name for name, _, _ in shards], buf)
    return dependencies, (terminal, bridge)


def emit_conclusion(dest: Path, terminals):
    dependencies = [name for pair in terminals for name in pair]
    imports = "".join(f"import {name}\n" for name in dependencies)
    source = imports + '''
namespace Tau4Covering
open Nine
/-- The optimum for intersecting four-sets on nine points with covering number at least four. -/
theorem nine_four_exact : ∃ F : Family (Fin 9), FourAdmissible 9 F ∧ F.card=41 ∧
    ∀ G, FourAdmissible 9 G → G.card≤41 := by
  refine ⟨nineFamily,nine_four_attained.1,nine_four_attained.2,?_⟩
  intro F h
  by_contra! big
  obtain ⟨p,hp,G,ok,size,petals,out,cap⟩ := normalize F h (by omega)
  rcases hp with rfl|rfl
  · have sat := raw_satisfied (Or.inl rfl) G ok size petals out cap
    exact Nine3.impossible _ (Nine3.satisfiesTable G sat)
  · have sat := raw_satisfied (Or.inr rfl) G ok size petals out cap
    exact Nine4.impossible _ (Nine4.satisfiesTable G sat)

#print axioms nine_four_exact
end Tau4Covering
'''
    write_source(dest / "NinePointMaximum.lean", source)
    return dependencies
