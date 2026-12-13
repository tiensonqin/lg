#!/bin/sh
# All targets share one object directory. The last executable must be
# determined by the requested inputs, even after another build replaced it.
set -eu
lg=$1
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
echo '(println "A")' > "$tmp/a.lg"
echo '(println "B")' > "$tmp/b.lg"
build() {
  src=$1
  out=$2
  expected=$3
  shift 3
  "$lg" build "$tmp/$src.lg" -o "$tmp/$out" "$@"
  actual=$("$tmp/$out")
  if [ "$actual" != "$expected" ]; then
    echo "Expected $expected from $src.lg -> $out, got $actual" >&2
    exit 1
  fi
}
build a first A
build b second B
build b first B
build a first A --byte
build b first B
build a second A
cp "$tmp/second" "$tmp/first"
build b first B
