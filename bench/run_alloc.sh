#!/usr/bin/env bash
# Build and run the native allocation/GC benchmark suite.
set -euo pipefail

ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$ROOT"

dune build bin/lg.exe
echo "OCaml $(ocamlopt -version) on $(uname -sm)"

LG="$ROOT/_build/default/bin/lg.exe"
if [ ! -x "$LG" ]; then
  echo "bench/run_alloc.sh: missing $LG" >&2
  exit 1
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/lg-alloc-bench.XXXXXX")
if [ "${LG_ALLOC_KEEP:-0}" = "1" ]; then
  echo "bench/run_alloc.sh: keeping build artifacts in $tmp" >&2
else
  trap 'rm -rf -- "$tmp"' EXIT
fi

src="bench/alloc_lg_workloads.lg"
exe="$tmp/alloc-bench"
objdir="$tmp/.lg-obj"

"$LG" build "$src" -o "$exe" >"$tmp/lg-build-1.log" 2>&1 || {
  cat "$tmp/lg-build-1.log" >&2
  exit 1
}

cp bench/alloc_driver.ml "$tmp/alloc_driver.ml"
(
  cd "$tmp"
  ocamlfind ocamlopt -package clj-core,rrbvec,unix,str -I "$objdir" -c alloc_driver.ml
) >"$tmp/driver-build.log" 2>&1 || {
  cat "$tmp/driver-build.log" >&2
  exit 1
}

LG_EXTRA_LINK="$tmp/alloc_driver.cmx" "$LG" build "$src" -o "$exe" >"$tmp/lg-build-2.log" 2>&1 || {
  cat "$tmp/lg-build-2.log" >&2
  exit 1
}

"$exe" "$@"
