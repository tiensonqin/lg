# Proof patterns for lg-generated Lean

This guide documents the proof patterns established while proving
`unify_sound` (the soundness of fuelled unification, ~1000 lines, zero
sorry). They are the reusable machinery for verifying lg-compiled
algorithms; each pattern is copy-pasteable. The emitter generates
`*.induct` mutual eliminators and `X.eq_`-style equation lemmas for free —
everything here builds on those.

## 1. The mutual eliminator pattern

lg mutual recursion compiles to Lean `mutual` blocks, which generate
`f.induct` eliminators with one motive per function. Always invoke with
explicit motives and final instantiation — never `apply` (it leaves
metavariables when a motive ignores a parameter):

```lean
theorem my_lemma (t : Tyx) (s : Subst) : P t s := by
  refine resolve.induct
    (motive1 := fun ts s' => Q ts s')   -- list function
    (motive2 := fun t s' => P t s')     -- type function
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t s
  -- exactly 10 bullets for resolve: 2 list cases, 3 scan cases,
  -- 4 composite cases, 1 ground-fallback case
```

Case order follows the function's match structure. Use
`#check @resolve.induct` to read off the exact case types before writing.

## 2. Scan-decide extraction

lg compiles boolean scan tests to `if decide (x = y) = true`. The hit
case gives `hdec : decide (x' = sid) = true` directly; the miss case
gives its negation, which needs conversion:

```lean
have hd : decide (x' = sid) = false := by
  cases h2 : decide (x' = sid) <;> simp_all
```

and the positive equation via `of_decide_eq_true hdec : x' = sid`.
To reduce the if in a hypothesis after rewriting: `rw [hd] at h` — rw
rewrites all occurrences and closes the trivial branches automatically.

## 3. Vacuous cases

Two shapes cover all impossible cases:

- constructor-shape mismatch in hypotheses:
  `simp only [resolve] at hn; nomatch hn` (or `simp at h`)
- the ground-type fallback case, driven by the eliminator's negative
  hypotheses:

```lean
· intro t2 s' hvar hlist htuple hfun hcon hn
  cases t2 with
  | tint => simp only [resolve] at hn; nomatch hn   -- if impossible
  | tvar x => exact absurd rfl (hvar x)             -- shape excluded
  ...
```

## 4. Substitution algebra spine (the unify proof)

The crux lemmas in dependency order — this structure recurs in any
substitution-based algorithm:

1. `resolve_compose` (singleton composition, unconditional):
   `resolve t (insert_bottom id ty s) = resolve (resolve t s) (scons id ty snil)`
   — scan-hit chains recurse identically because bottom insertion recurses
   into every tail. Pure eliminator induction; composite cases often close
   definitionally after `simp only [resolve]` + `rw [ih]`.
2. `vars_from`: output variables come from the input type or the
   substitution's binding types. Triangularity-independent.
3. `output_vars_unbound`: under triangularity, output variables are
   globally unbound. The scan cases need all three triangularity conjuncts.
4. `resolve_unbound_fixed` → `resolve_idem`: idempotence.
5. `reresolve`: two-stage resolution equals one-pass under extension.
   Base case is idempotence; each step is unconditional compose algebra —
   triangularity is needed ONLY at the base. State it with the hypothesis
   after the colon (`: triangular s → ...`) so induction generalizes.

## 5. Triangularity

The positional invariant scan-resolution needs, as a cons-recursive Prop:

```lean
def triangular : Subst → Prop
  | snil => True
  | scons x ty stail =>
      triangular stail ∧ subst_refs x stail = false ∧ (∀ v, occurs_in v ty = true → v ≠ x)
```

- conjunct 2 bans back-references (deeper bindings referencing the head)
- conjunct 3 bans self-reference
- preservation (`triangular_insert`) needs: inserted type's variables
  globally unbound (from `output_vars_unbound`) + the occurs check
- it is an *inductive invariant of construction*, not a user constraint:
  resolve-before-bind + bottom-insert + occurs-check maintain it

## 6. Fuel induction with the conjunction trick

Fuelled functions recurse only on the predecessor fuel, so plain fuel
induction suffices — no well-founded eliminator needed. Prove mutually
recursive theorems as a conjunction:

```lean
theorem unify_sound (f : Fuel) :
    (∀ a b s s', triangular s → unify a b s f = some s' → P) ∧
    (∀ xs ys s s', triangular s → unify_pair_list xs ys s f = some s' → Q) := by
  induction f with
  | fz => constructor <;> · intro ...; simp only [unify] at h; nomatch h
  | fs fp ih =>
      obtain ⟨ihu, ihp⟩ := ih
      ...
```

## 7. Split-case trees for generated matches

`simp only [unify] at h` then `split at h` repeatedly. `split` introduces
discriminant equations (`heq✝ : resolve a s = Tyx.tvar id`) automatically —
these are essential, don't reconstruct them manually. Binder names are
unpredictable: either probe with `trace_state` first, or use `_` arguments
and let the equation hypotheses (`hhead : unify xh yh s fp = some ov`)
drive unification.

Vacuous leaves (`none = some s'`) close with `nomatch h`. Success leaves
(`some x = some s'`) need `injection h with hs; subst hs` first.

## 8. Extension preservation

Equations established at intermediate states lift to final states:

```lean
inductive Extends : Subst → Subst → Prop
  | refl / step (bottom-insertion)

extends_preserve : Extends s' s → resolve x s = resolve y s → resolve x s' = resolve y s'
```

Each step is singleton-composition algebra on both sides. Multi-step
threading (the tfun two-phase pattern) chains via `extends_trans` and the
`unify_extends`/`unify_triangular` invariant lemmas, which share the same
case tree as the main theorem — prove them first as warm-up; the main
proof reuses the exact skeleton.

## Cost observations

- ~20% of proof lines are boilerplate (vacuous cases, unfolds, fallback
  enumerations). The rest is mathematical content — automation should
  target the boilerplate, not the content.
- Proving the invariant lemmas (`unify_extends`, `unify_triangular`)
  before the main theorem is not overhead — their case trees ARE the
  main proof's skeleton.
- The occurs check is not optional complexity: its hypothesis is exactly
  what the compositionality lemmas need. Removing it makes the algorithm
  unprovable, not simpler.
