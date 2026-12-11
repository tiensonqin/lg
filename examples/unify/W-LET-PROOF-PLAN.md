# The let-generalization soundness battle — proof architecture

Status: in progress. Lambda-fragment soundness proven (`w_sound` with `no_elet`).
This document is the exact design for the remaining capture-avoidance mechanism.

## The problem precisely

`has_type_subst` (substitution invariance of typing) needs, in its `ty_var` case,
the instantiation-resolution commutation:

    resolve (rename_apply rs body) σ = rename_apply (map_vals (resolve · σ) rs) (resolve body σ)

The proven `instantiate_resolve_commute` requires apartness of the scheme's
quantified variables `k` from σ: (A1) `bound k σ = false`, (A2) `refs k σ = false`.

## Why naive protection fails — the two counterexamples

1. **genvars occur in refs**: inferring `fn x => (x int)` binds
   `c ↦ tfun[tint](tvar wca)` where `wca` is exactly a variable that gets
   generalized. So generalized variables CAN sit inside binding values of the
   substitution at the generalization point. Refs-absence is FALSE in
   application — the naive strong invariant is unprovable, not just hard.

2. **BUT refs presence is harmless unless exposed through a chain**: capture
   happens only when some variable `w` that occurs in types in flight
   resolves THROUGH the substitution to a bare `tvar gv` — i.e. a chain
   `w ↦ … ↦ tvar gv` exists. Then resolution exposes `gv` in positions where
   the renaming will/won't apply inconsistently.

## The load-bearing lemma: resolution shape

`resolve_bare_tvar` (proven): `resolve t s = tvar gv` implies `t` itself is a
variable. Resolution is structural on non-variables — bare-variable outputs
come only from variable chains in the substitution. **The capture problem is
purely a chain problem.**

## The key invariant: chain non-exposure

Define: `x` chains to `gv` in `s` iff `resolve (tvar x) s = tvar gv`.

INVARIANT (chain non-exposure): during inference, for the protected set `P`,
no variable `x` that can appear in inference inputs chains to any `gv ∈ P`.

Why it holds at the generalization point — the crux of HM's correctness:
if an env-free variable `w` chains to `gv` in `wsv`, then `gv` is free in
`env_resolve e wsv` (every occurrence of `w` in env scheme bodies resolves to
`gv` — `occurs_chain_image`, proven). But `generalize` quantifies exactly the
variables NOT free in the resolved environment. Contradiction. Hence no
env-free variable chains to a genvar. Fresh variables (≥ watermark) never chain
to genvars either, because chain links form only by binding variables to
resolution outputs, and resolution outputs expose genvars only through chains
(circular, but the circle has no base case — well-founded on inference steps).

## Proof obligations in order

1. [done] `resolve_bare_tvar` — bare outputs are variable inputs
2. [done] `occurs_chain_image` — chain-image survival through resolution
3. [done] `w_infer_prot` — protection invariant (strong form; the bound part
   remains useful, the refs part is what applications can't use)
4. [todo] refined commutation: `instantiate_resolve_commute` weakened —
   replace refs-absence A2 by chain-non-exposure: no variable free in the
   scheme body or in renaming values chains to a quantified key under σ.
   (The existing apartness A1+A2 implies this; the refined version is what
   the application can actually discharge.)
5. [todo] chain invariant through unify: `unify` inputs that don't chain to
   `gv` produce substitutions preserving chain-non-exposure. At bind points:
   binding `x ↦ resolve-input` — new chains start at `x`; the chain target is
   the resolution output's chain end, which is input-controlled.
6. [todo] master invariant through `w_infer`: the simultaneous induction
   threading (a) numeric watermark, (b) env-freeness classification of input
   variables, (c) chain non-exposure for protected `P`.
7. [todo] `has_type_subst` `ty_let` case + `w_sound` `elet` assembly —
   mechanical given the above.

## Effort estimate honesty

Steps 4-6 are the research-grade core of HM metatheory mechanization
(Narboux-Nipkow 1999's main substance). Multiple interacting invariants;
expect several hundred lines of dense proof.
