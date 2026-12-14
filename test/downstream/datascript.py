"""Run the pinned DataScript SQLite and Lean suites against this LG checkout."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
REV = (HERE / "datascript-lg.rev").read_text().strip()
LEAN = "leanprover/lean4:v4.35.0"


def prepare(repo, work):
    # Archive the exact commit, ignoring local builds, dependencies and edits.
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", repo, "archive", REV, "lg", "native", "test",
                        "script", "formal/lean"], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", work], stdin=archive, check=True)
    # The pinned scripts delete fixed paths, including WAL files, before use.
    for path in ("script/verify-sqlite-storage.sh", "lg/datascript-sqlite-test.lg",
                 "test/sqlite_storage_stress.ml", "script/bench-sqlite-row-storage.sh",
                 "lg/datascript-sqlite-bench.lg"):
        target = work / path
        data = target.read_bytes()
        if b"/tmp/datascript-lg-" not in data:
            raise RuntimeError(f"Review temporary file handling in {path}")
        target.write_bytes(data.replace(b"/tmp/datascript-lg-", os.fsencode(work / "db-")))


def correspondence(work, compiler):
    d = work / "formal/lean"
    subprocess.run([compiler, "emit", "lg/datascript-core.lg", "-I", "lg", "--backend=lean",
                    "-o", d / "DatascriptCoreGen.lean"], cwd=work, check=True)
    lean = ["elan", "run", LEAN, "lean", "-R", "."]
    for module in ("CljsStringOrder", "DatascriptCoreGen"):
        subprocess.run([*lean, "-o", module + ".olean", module + ".lean"], cwd=d, check=True)
    source = d / "DatascriptCoreCorrespondence.lean"
    reports = subprocess.check_output([*lean, source.name], cwd=d, text=True,
                                      env=dict(os.environ, LEAN_PATH="."))
    names = {line.split()[2] for line in source.read_text().splitlines()
             if line.startswith("#print axioms ")}
    if len(names) != 11 or "sorryAx" in reports:
        raise RuntimeError("Unexpected correspondence proof coverage or sorryAx")
    for name in names:
        prefix = f"'DatascriptCoreCorrespondence.{name}' "
        if not any(prefix + suffix in reports.splitlines() for suffix in (
                "does not depend on any axioms",
                "depends on axioms: [propext, Classical.choice, Quot.sound]")):
            raise RuntimeError(f"Missing or unexpected axiom report for {name}")
    print(f"Checked {len(names)} generated Lean correspondence proofs")


def benchmark(work, env):
    # Measure the populate process alone. Exclude compiler memory and the
    # relational comparison from the LG allocation count.
    source = work / "lg/datascript-sqlite-bench.lg"
    data = source.read_text()
    data = data.replace("(:require ", "(:require [ocaml.Gc :as gc] ", 1)
    data = data.replace("(populate-ds)", """(let [start (gc/allocated_bytes)]
      (populate-ds)
      (println "ds allocated bytes" (- (gc/allocated_bytes) start)))""")
    source.write_text(data)
    script = work / "script/bench-sqlite-row-storage.sh"
    flag = "-l" if sys.platform == "darwin" else "-v"
    script.write_text(script.read_text().replace("DS_BENCH_MODE=populate ",
                                                f"DS_BENCH_MODE=populate /usr/bin/time {flag} "))
    output = subprocess.check_output(["bash", script], cwd=work, env=env, text=True)
    print(output, end="")
    if ("ds allocated bytes" not in output or "error:" in output or
            output.count(" count 20\n") != 20):
        raise RuntimeError("Unexpected import or pagination result")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT.parent / "datascript-lg")
    parser.add_argument("--bench", action="store_true", help="run the storage benchmark instead")
    args = parser.parse_args()
    subprocess.run(["dune", "build", "bin/lg.exe"], cwd=ROOT, check=True)
    compiler = ROOT / "_build/default/bin/lg.exe"
    switch = subprocess.check_output(["opam", "switch", "show"], text=True, cwd=ROOT).strip()
    env = dict(os.environ, LG_ROOT=str(ROOT), LG_COMPILER=str(compiler), OPAM_SWITCH=switch)
    print(f"Testing {compiler} against DataScript {REV}", flush=True)
    with tempfile.TemporaryDirectory(prefix="lg-ds-", dir="/tmp") as tmp:
        work = Path(tmp)
        prepare(args.repo, work)
        if args.bench:
            benchmark(work, env)
            return
        test = work / "lg/datascript-sqlite-test.lg"
        marker = "(def page-db1 (sql/sqlite-db page-conn))"
        source = test.read_text()
        if source.count(marker) != 1:
            raise RuntimeError("Review cursor test insertion point")
        test.write_text(source.replace(marker, marker + "\n" + (HERE / "cursor.lg").read_text()))
        subprocess.run(["bash", "script/verify-sqlite-storage.sh"], cwd=work, env=env, check=True)
        correspondence(work, compiler)


if __name__ == "__main__":
    main()
