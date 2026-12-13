#!/bin/sh
# A semantic probe for properties that equal printed output can hide.
set -eu
lg=$1
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
cp test/_parametric.lg test/parametric.lg "$tmp/"
"$lg" lgi "$tmp/_parametric.lg" >/dev/null
"$lg" lgi --check "$tmp/_parametric.lg" >/dev/null
"$lg" emit "$tmp/parametric.lg" -o "$tmp/program.ml" >/dev/null
# The prelude declares dyn, so inspect only the program modules.
sed -n '/^module M_parametric = struct/,$p' "$tmp/program.ml" > "$tmp/body.ml"
grep -q '^module Parametric = struct' "$tmp/body.ml"
if grep -En 'Lg_rt\.(D[A-Z]|as_)|Clj_core\.Seq\.to_list|<fn>|<poly>' "$tmp/body.ml"; then
  echo "Unexpected dynamic conversion or eager realization in parametric code" >&2
  exit 1
fi
"$lg" build "$tmp/parametric.lg" -o "$tmp/program" --byte
"$tmp/program" > "$tmp/result"
diff -u test/parametric.out "$tmp/result"
