#!/usr/bin/env python3
"""Replay the two nine-point refutations in the Lean kernel using ordinary proof terms."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from nine_kernel.emit import emit_case, emit_conclusion, write_source
from nine_kernel.resolution import dimacs, lrat_additions, reconstruct

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "verification/nine"


def input_digest():
    files = {Path(__file__).resolve(), ROOT / "lake-manifest.json", ROOT / "lakefile.toml", ROOT / "lean-toolchain"}
    files.update((ROOT / "scripts/nine_kernel").glob("*.py"))
    files.add(ROOT / "scripts/nine_kernel/DeriveRows.lean")
    for number in (3, 4):
        for suffix in ("cnf", "lrat", "keys"):
            files.add(DATA / f"case-{number}.{suffix}")
    pending = ["Tau4Covering.ResolutionInput"]
    while pending:
        module = pending.pop()
        source = ROOT / (module.replace(".", "/") + ".lean")
        if source in files:
            continue
        files.add(source)
        pending.extend(re.findall(r"^(?:public )?import (Tau4Covering(?:\.\w+)*)\s*$", source.read_text(), re.M))
    digest = hashlib.sha256()
    for source in sorted(files):
        digest.update(str(source.relative_to(ROOT)).encode() + b"\0")
        with source.open("rb") as stream:
            for block in iter(lambda: stream.read(1024*1024), b""):
                digest.update(block)
    return digest.hexdigest()


def generate(directory, case):
    state = directory / f"case-{case}.json"
    with state.with_suffix(".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if state.exists():
            saved = json.loads(state.read_text())
            if all((directory / f"{m}.lean").is_file() for m in saved["dependencies"]):
                return saved
        prefix = DATA / f"case-{case}"
        variables, clauses = dimacs(prefix.with_suffix(".cnf"))
        keys = [list(map(int, row.split())) for row in prefix.with_suffix(".keys").read_text().splitlines()]
        if variables != len(keys):
            raise ValueError(f"case {case}: inconsistent number of variables")
        proof = reconstruct(clauses, lrat_additions(prefix.with_suffix(".lrat")))
        graph, terminal = emit_case(directory, case, proof, keys, clauses)
        saved = {"dependencies": graph, "terminal": terminal}
        write_source(state, json.dumps(saved, indent=2) + "\n")
        return saved


def lake_variable(name):
    return subprocess.check_output(["lake", "env", "printenv", name], cwd=ROOT, text=True).strip()


def build(directory, graph, jobs, memory):
    subprocess.run(["lake", "build", "Tau4Covering.ResolutionInput"], cwd=ROOT, check=True)
    env = dict(os.environ, PATH=lake_variable("PATH"), LEAN_PATH=str(directory)+os.pathsep+lake_variable("LEAN_PATH"))
    lean = shutil.which("lean", path=env["PATH"])
    if not lean:
        raise RuntimeError("Lean missing from the Lake environment")

    def compile_one(name):
        source = directory / f"{name}.lean"
        obj = source.with_suffix(".olean")
        with source.with_suffix(".lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if obj.is_file():
                return
            log = source.with_suffix(".log")
            with tempfile.TemporaryDirectory(dir=directory) as tmp:
                candidate = Path(tmp) / obj.name
                args = [lean, "-j1", "-s", "16384", "-M", str(memory), "-R", str(directory),
                        "-o", str(candidate), str(source)]
                with log.open("w") as out:
                    result = subprocess.run(args, cwd=ROOT, env=env, stdout=out, stderr=subprocess.STDOUT)
                if result.returncode:
                    raise RuntimeError(f"{name} failed, see {log}")
                candidate.replace(obj)
            print(f"kernel accepted {name}", flush=True)

    completed = {m for m in graph if (directory / f"{m}.olean").is_file()}
    pending = {name: set(deps) for name, deps in graph.items() if name not in completed}
    running = {}
    with ThreadPoolExecutor(jobs) as pool:
        while pending or running:
            ready = [n for n, deps in pending.items() if deps <= completed]
            ready.sort(key=lambda n: ("Input" in n, n))
            for name in ready[:jobs-len(running)]:
                running[pool.submit(compile_one, name)] = name
                del pending[name]
            if not running:
                raise RuntimeError("cyclic or incomplete Lean module graph")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                future.result()
                completed.add(running.pop(future))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", type=int, choices=[3, 4])
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--memory-mb", type=int, default=10000, help="Lean memory limit per worker")
    parser.add_argument("--emit-only", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1 or args.memory_mb < 1:
        parser.error("jobs and memory must be positive")
    directory = ROOT / ".lake/nine-kernel" / input_digest()
    directory.mkdir(parents=True, exist_ok=True)
    print(directory, flush=True)
    graph = {}
    terminals = []
    for case in [args.case] if args.case else [3, 4]:
        saved = generate(directory, case)
        graph.update(saved["dependencies"])
        terminals.append(saved["terminal"])
    if args.case is None:
        graph["NinePointMaximum"] = emit_conclusion(directory, terminals)
    if not args.emit_only:
        build(directory, graph, args.jobs, args.memory_mb)


if __name__ == "__main__":
    main()
