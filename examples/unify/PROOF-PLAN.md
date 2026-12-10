# Unification soundness — proof plan and status

Target theorem:

    unify a b s f = some s' → resolve a s' = resolve b s'

quantified over successful runs at any fuel. Production termination means
some fuel suffices, so this transfers to the production implementation.

## Proven (UnifyProofs.lean, zero sorry)

1. `resolve_sn` — empty substitution is the identity.
2. `resolve_tvar_skip` — scanning a variable other than the head-bound one
   ignores the head binding (one-step, the rest of the scan is identical).
3. `resolve_insert` — a fresh head binding does not affect resolution of
   types in which the variable does not occur syntactically.

## Model soundness fix

`ty-eq` compared tcon by constructor name only — an unsound fast path
(name equality says nothing about type arguments). Production uses
physical equality (`a == b` in src/typ.ml), which is sound; the model now
takes the conservative path for composite types. This is exactly the class
of bug the verification exists to catch.

## Next layer (the crux)

The binding and continuation cases of the soundness induction need
compositionality of resolution under extension, in some form of:

    resolve t (scons x ty s)  vs  resolve (resolve t s) extended

Scan-resolution is only fully correct for triangular substitutions:
binding at position k may only reference variables bound deeper than k.
Non-triangular substs make resolve non-idempotent (counterexample:
`[v ↦ int, x ↦ v]` resolves x to the still-assigned `tvar v`).

Planned structure:

4. `ty_eq_sound` — ty_eq x y = true → x = y (mechanical).
5. Triangularity predicate + unify produces triangular substs
   (invariant preservation — the occurs check's real role).
6. Resolve idempotence for triangular substs.
7. Compositionality under single extension (needs 5/6).
8. Chain lemma: resolve a s = tvar id → resolve a (scons id ty s) = resolve ty s.
9. Soundness of the binding case, decomposition cases, continuations.
10. Main theorem by induction on fuel, mutual with the pair-list version.

## Eliminator usage pattern (well-founded recursion)

`resolve.induct` leaves the subst instantiation as a metavariable when the
motive ignores it. Use `refine resolve.induct (motive1 := ..) (motive2 := ..)
?_ .. ?_ t s` with explicit final instantiation; bullets solve the cases in
order. Bool-or decomposition: `Bool.or_eq_false_iff`.
