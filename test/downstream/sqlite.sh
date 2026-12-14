#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
dune build bin/lg.exe
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
_build/default/bin/lg.exe build test/downstream/sqlite.lg -o "$work/query"
"$work/query" > "$work/result"
printf 'row\n42\ndone\n' | diff -u - "$work/result"
