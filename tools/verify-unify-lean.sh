#!/usr/bin/env bash
# Reproduce and verify the Lean backend output for examples/unify/unify.lg.
#
# The check is intentionally self-contained apart from the compiler binary:
# regenerate UnifyGen.lean into a fresh temporary directory, compare it with
# the checked-in snapshot byte-for-byte, then elaborate the fresh generated
# file together with the Algorithm W proofs using the pinned Lean toolchain.

set -euo pipefail

ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
LG="$ROOT/_build/default/bin/lg.exe"
SRC="$ROOT/examples/unify/unify.lg"
PROOF_DIR="$ROOT/examples/unify/lean"
SNAPSHOT="$PROOF_DIR/UnifyGen.lean"
PROOFS=(
  "$PROOF_DIR/UnifyProofs.lean"
  "$PROOF_DIR/UnifyCompleteness.lean"
  "$PROOF_DIR/WCompleteness.lean"
  "$PROOF_DIR/LetCover.lean"
  "$PROOF_DIR/WPrincipal.lean"
)
TOOLCHAIN="leanprover/lean4:v4.37.0-rc2"

fail() {
  echo "verify-unify-lean: error: $*" >&2
  exit 1
}

command -v elan >/dev/null 2>&1 \
  || fail "elan is not on PATH (install the pinned CI toolchain or use your usual elan installation)"
[ -x "$LG" ] \
  || fail "compiler binary missing; run: opam exec -- dune build bin/lg.exe"
[ -f "$SRC" ] || fail "missing source: $SRC"
[ -f "$SNAPSHOT" ] || fail "missing snapshot: $SNAPSHOT"
for proof in "${PROOFS[@]}"; do
  [ -f "$proof" ] || fail "missing proofs: $proof"
done

if ! elan run "$TOOLCHAIN" lean --version >/dev/null 2>&1; then
  echo "verify-unify-lean: installing $TOOLCHAIN with elan"
  elan toolchain install "$TOOLCHAIN" >/dev/null
fi
lean_version=$(elan run "$TOOLCHAIN" lean --version 2>/dev/null | head -n 1 || true)
case "$lean_version" in
  *"version 4.37.0-rc2"*) ;;
  *) fail "expected Lean 4.37.0-rc2 from $TOOLCHAIN, got: $lean_version" ;;
esac

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

"$LG" emit --backend lean -o "$tmp/UnifyGen.lean" "$SRC" \
  >"$tmp/emit.stdout" 2>"$tmp/emit.stderr" \
  || { cat "$tmp/emit.stdout"; cat "$tmp/emit.stderr" >&2; fail "lg Lean emission failed"; }

if ! cmp -s "$SNAPSHOT" "$tmp/UnifyGen.lean"; then
  echo "verify-unify-lean: generated output differs from the checked-in snapshot" >&2
  diff -u "$SNAPSHOT" "$tmp/UnifyGen.lean" | sed -n '1,120p' >&2 || true
  exit 1
fi

cat "$tmp/UnifyGen.lean" "${PROOFS[@]}" > "$tmp/UnifyVerify.lean"
cat >> "$tmp/UnifyVerify.lean" <<'EOF'

namespace Unify

/- This expectation is exact: adding any admitted or otherwise nonstandard
   axiom dependency to a checked theorem makes #guard_msgs fail elaboration. -/
/--
info: 'Unify.w_sound_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms w_sound_full

/--
info: 'Unify.w_infer_complete_hm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms w_infer_complete_hm

/--
info: 'Unify.w_principal_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms w_principal_closed

/--
info: 'Unify.w_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms w_principal

end Unify
EOF

set +e
elan run "$TOOLCHAIN" lean "$tmp/UnifyVerify.lean" \
  >"$tmp/lean.stdout" 2>"$tmp/lean.stderr"
lean_rc=$?
set -e

cat "$tmp/lean.stdout"
cat "$tmp/lean.stderr" >&2

if [ "$lean_rc" -ne 0 ]; then
  fail "Lean elaboration or the standard-axiom guard failed (exit $lean_rc)"
fi

# Lean exits successfully for declarations completed with sorry/admit and
# only prints a warning. Reject that warning explicitly; unrelated linter
# warnings in the existing proof development remain non-fatal.
if grep -E 'declaration uses .sorry.' "$tmp/lean.stdout" "$tmp/lean.stderr" >/dev/null 2>&1; then
  echo "verify-unify-lean: admitted declarations are not allowed:" >&2
  grep -E 'declaration uses .sorry.' "$tmp/lean.stdout" "$tmp/lean.stderr" >&2 || true
  exit 1
fi

echo "verify-unify-lean: ok (snapshot reproduced; soundness, completeness, and principal typing proved with standard axioms only)"
