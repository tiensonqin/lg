# Algorithm W soundness — proof architecture

Status: model complete and dual-compiling (`w_infer`, 8/8 functional tests),
typing judgment `HasType` + `InstOf` infrastructure in place, `w_sound_int`
base case proven. The remaining proof is literature-scale; this document
maps the dependency structure so work can proceed incrementally.

## Target theorem

```
w_sound: triangular s →
  w_infer e ex s c f = some (mk_wresult t s' c') →
  HasType (env_resolve e s') ex (resolve t s')
```

by structural induction on `ex` (fuel only appears inside unify).

## Lemma dependency graph (bottom-up)

1. **Instantiation correctness** (var case core). `instantiate` output IS
   an instance of the scheme, and crucially remains one after resolution
   by any extension substitution. This is exactly where
   `resolve_rename_commute` applies — BUT the naive application hits the
   apartness wall, see below.

2. **The apartness invariant** (the research-depth content). The
   commutation kernel requires keys(rs) unbound/unreferenced in σ. In W,
   scheme variables CAN in principle collide with substitution vars. The
   classical resolution: the counter invariant — every type variable in
   the environment, the substitution, and the types in play is `< c`,
   and `build_renaming` only introduces vars in `[c, next)`. Additionally
   the generalized variables of an environment scheme are immune to later
   substitutions (they are chosen free-of-environment at generalization
   time and the substitution only ever binds inference variables).
   Formalizing this needs:
   - `w_infer_counter`: all variables in output type/substitution are
     bounded by the threading counter (a vars_from-style bound lemma)
   - `env_resolve` interaction with instantiation freshness

3. **Substitution invariance of typing** (the mega-lemma):
   `HasType Γ e t → HasType (env_resolve Γ σ) e (resolve t σ)` for
   triangular σ. Case analysis:
   - ty_var: instance composition — if `rename_apply rs body = t` then
     `resolve t σ` is an instance of the resolved scheme body via the
     commutation kernel (needs apartness: keys(rs) apart from σ — the
     invariant from step 2 must be threaded into the judgment or
     re-established per case)
   - ty_lam/ty_app: structural, IH-driven
   - ty_let: needs generalization correctness below

4. **Generalization correctness**: if `HasType Γ e t` and the generalized
   variables are not free in `env_resolve Γ σ`, then instances of the
   generalized scheme are typing-preserving. In practice the let case of
   the main theorem needs: the generalized scheme's instances at the use
   sites are sound, which folds into substitution invariance.

5. **Unify correctness** — DONE (`unify_sound`): successful unification
   equates resolutions. Used in the app case: after unifying `wtf` with
   `wta → b`, both sides resolve equal, giving the function-type shape
   the app rule requires.

6. **Main theorem** assembly: induction on expressions with the counter
   invariant and triangularity threaded. The app case additionally needs
   `unify_extends`/`unify_triangular` (both DONE) to chain the inference
   state through the two recursive calls and the unification.

## What is already in hand

- `unify_sound`, `unify_extends`, `unify_triangular`, `reresolve`,
  `resolve_compose` — the scan-resolution algebra
- `resolve_rename_commute` — the commutation kernel with exact apartness
- `build_renaming_keys`, `instantiate_resolve_commute` — freshness to
  apartness bridging
- `instantiate_output_vars` — instantiation invents nothing
- `HasType`, `InstOf`, `w_sound_int` — judgment infrastructure

## Honest cost estimate

The counter-invariant layer (step 2) is the new mathematical content and
the deepest part: it is a heap-style separation invariant threaded through
a state-passing computation, essentially the reason the W soundness proof
is a paper and not an exercise. Steps 3 and 6 are large but mechanical
given 2. Estimate: several sessions of incremental work at the pace
established so far.
