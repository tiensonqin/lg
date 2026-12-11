# W let-generalization soundness — proof plan and exact current state

## Status as of commit 2b21851 (2026-12-12)

`w_infer_master` compiles with **zero errors and exactly one sorry**.
The master invariant (4-conjunct simultaneous induction, generalized in the
protected set P) is closed for ALL five expression cases except a single
point in the elet conjunct-4 extraction.

The one sorry: elet case, conjunct-4, residual position —
`u` bound in `wsv`, `u ∉ G`, `u` non-env-free-raw in `e`, `k2 ∈ G`:
goal `occurs_in k2 (resolve (Tyx.tvar u) wsv) = false`.
**This goal is FALSE in general** (counterexample: `fn y => (y int)` binds
`y ↦ tfun[tint](tvar f)` where `f` is generalized). The position inside the
`b4`-premise supply is therefore unprovable — the extraction must be
RESTRUCTURED so that exposure-carrying `u` bypass `b4` entirely.

## What IS proven (all zero-sorry)

- unify soundness, Extends, triangularity preservation
- instantiate freshness/sharp classification, commutation (plain + refined)
- refined commutation `instantiate_resolve_commute_refined`: A2 weakened to
  embedded-exposure freedom
- `unify_preserves_no_exposure`, `unify_never_binds_clean`
- `has_type_subst_strong` + `HasTypeA` — full-language substitution
  invariance of annotated derivations (the declarative side is CLOSED)
- `w_sound` for the lambda fragment
- `w_infer_prot` — protection invariant
- `env_chain_expose`, `env_embed_expose` — HM correctness heart
- in the master elet extraction: u ∈ G closed via `b1`-unbound trivial
  resolution; env-free-raw `u` closed via `henvext`; `u` unbound-in-`wsv`
  closed trivially

## The exact remaining work

### Step 1: restructure the conjunct-4 extraction

Before applying `b4`, case-split (classical or bool):
- Case A: `∀ k2 ∈ G, occurs_in k2 (resolve (tvar u) wsv) = false` — use `b4`
  as now (P-keys by `v4`, G-keys by the case).
- Case B: some `k2 ∈ G` is exposed — use the FREEZING path instead:
  `resolve (tvar u) s' = resolve (tvar u) wsv`, then `v4 u hu k hk`
  transfers P-nonexposure directly. `b4` is not needed in this case.

### Step 2: prove the freezing invariant `w_infer_frozen`

Shape (design validated against all failure modes in the session of
2026-12-12 — this is the N&N-style non-participation invariant):

```
theorem w_infer_frozen (e ex s c f t s' c') htri hs he h :
  ∀ u, u < c → mem_int u (env_free_vars e) = false →
    mem_int u (env_free_vars (env_resolve e s)) = false →
    mem_int u (env_free_vars (env_resolve e s')) = false ∧
    occurs_in u t = false ∧ resolve-freezing/binding facts
```

Key validated insights for the proof:
- `vars_from_neg` avoids the input-classification problem: exposure in
  resolved inputs requires raw occurrence or value-embedding
- the non-resolve-free preservation conjunct is what makes the eapp
  threading inductive (u cannot become resolve-free without participating)
- env-free leaves of u's resolution are P-clean in s' by the master
  conjunct 2 (b2) — only non-env-free leaves need non-participation
- leaves of u's wsv-resolution are all non-P (by v4)
- quantified-in-x2-scheme is excluded in the residual since u ∉ G;
  other schemes' svars membership needs `env_quant_absent` casing
- the bb-application supplies: u non-env-free-raw in extended env
  (u ∉ x2-scheme-free because x2-scheme-free vars are either in G or
  env-free-in-resolve), u < wcv numerically

### Step 3: final assembly `w_sound_full`

Mirror `w_sound` (line 2567) but for full expressions producing
`HasTypeA s'`-annotated derivations, then erase annotations via
`has_type_subst_strong` (line 4639). The apartness discharge at
ta_var/ta_let nodes uses master conjuncts 1/2 (`scheme_apart` only ever
quantifies over raw-body variables = env-free-raw, so conjunct 2 suffices)
and the generalized-scheme apartness at the elet node uses the master
invariant at protected set G++P.

## Effort honesty

Steps 1-2 are the research-grade residue (N&N 1999's core). Step 2 is a
`w_infer_prot`-scale companion induction (~200-400 dense lines) whose
design is fully validated above; step 1 and 3 are mechanical.


## Update 2026-12-12 (session 2): w_infer_frozen implementation started

`w_infer_frozen` skeleton appended at end of UnifyProofs.lean with statement:

```
∀ u, u < c → mem_int u (env_free_vars e) = false →
  mem_int u (env_free_vars (env_resolve e s)) = false →
  mem_int u (env_free_vars (env_resolve e s')) = false ∧ occurs_in u t = false
```

eint/evar cases PROVEN. elam case mostly written (uncompiled). eapp/elet are
sorries. KEY DESIGN ISSUES DISCOVERED in elam:

1. the lambda output type is `tfun [resolve (tvar c) ws] wt` — the domain is
   RESOLVED. u-exposure in `resolve (tvar c) ws` is contradicted via
   `env_embed_expose` since c is env-free-raw in the extended env — but this
   needs `env_quant_absent u` of the extended env, whose TAIL part is NOT
   provable in general (u may sit in other schemes' svars). RESOLUTION:
   either add `env_quant_absent u e` as a premise of w_infer_frozen (check
   the residual-sorry application supplies it — u ∉ G gives x2-scheme
   absence but other schemes need henvquant-style threading — since in the
   master invariant application the protected set P covers ALL quantified
   variables, u ∉ P++G should give it), or prove a variant of
   env_embed_expose without the quant_absent premise by casing on whether
   gv is quantified in the exposing scheme.
2. env_free_vars of the extended env at ws decomposes by mem_append_int —
   extracting the tail component gives the original-env conclusion.
3. mono_scheme is a def not a constructor — needs `simp only [mono_scheme]`
   before mem_mono_tvar_scheme applies; `resolve (tvar c) s = tvar c` by
   subst_below_unbound + resolve_unbound_self.

compile status: file currently has the new skeleton with sorries in
eapp/elet of w_infer_frozen plus the original master sorry — UNCOMPILED
since the elam-output edit. Next step: finish elam compile, then write
eapp (unify input exposure via occurs_resolve_source + env_embed_expose
casing + output-absence from IH) and elet cases.
