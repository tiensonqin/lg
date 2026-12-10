/- UnifyProofs.lean — soundness layer for the pure unification model.

   Architecture: resolve/occurs are total functions, so the algebra of
   resolution is unconditional; only unify itself is fuelled, and the
   soundness theorem is a direct equality of resolve — no fuel reasoning
   appears in the helper layer. -/

namespace Unify

/-- resolving against the empty substitution is the identity. -/
theorem resolve_sn (t : Tyx) : resolve t Subst.snil = t := by
  refine resolve.induct
    (motive1 := fun ts _ => resolve_list ts Subst.snil = ts)
    (motive2 := fun t _ => resolve t Subst.snil = t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t Subst.snil
  · intro s; simp only [resolve_list]
  · intro s h t ih2 ih1
    simp only [resolve_list]
    rw [ih2, ih1]
  · intro x; simp only [resolve]
  · intro x sid sty stail _ _
    simp only [resolve]
  · intro x sid sty stail _ _
    simp only [resolve]
  · intro s e ih
    simp only [resolve]
    rw [ih]
  · intro s es ih
    simp only [resolve]
    rw [ih]
  · intro s args ret iha ihr
    simp only [resolve]
    rw [iha, ihr]
  · intro s n xs ih
    simp only [resolve]
    rw [ih]
  · intro t s hvar hlist htuple hfun hcon
    cases t with
    | tint => simp only [resolve]
    | tbool => simp only [resolve]
    | tstr => simp only [resolve]
    | tunit => simp only [resolve]
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)

/-- one-step scan skip: resolving a variable other than the head-bound
    one ignores the head binding — the rest of the scan is syntactically
    identical. -/
theorem resolve_tvar_skip (v x : Int) (ty : Tyx) (s : Subst) (hne : v ≠ x) :
    resolve (Tyx.tvar v) (Subst.scons x ty s) = resolve (Tyx.tvar v) s := by
  simp only [resolve]
  have h : decide (v = x) = false := by
    simp [hne]
  rw [h]
  simp

/-- head-insertion irrelevance: a fresh binding at the head does not
    affect resolution of types in which the variable does not occur
    syntactically. Scan cases close by resolve_tvar_skip; composite
    cases use the induction hypotheses. -/
theorem resolve_insert (x : Int) (ty : Tyx) (t : Tyx) (s : Subst) :
    occurs_in x t = false → resolve t (Subst.scons x ty s) = resolve t s := by
  refine resolve.induct
    (motive1 := fun ts s' => occurs_in_list x ts = false → resolve_list ts (Subst.scons x ty s') = resolve_list ts s')
    (motive2 := fun t s' => occurs_in x t = false → resolve t (Subst.scons x ty s') = resolve t s')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t s
  · intro s' _
    simp only [resolve_list]
  · intro s' h t2 ih2 ih1 hn
    simp only [resolve_list]
    simp only [occurs_in_list, Bool.or_eq_false_iff] at hn
    rw [ih2 hn.1, ih1 hn.2]
  · intro x' hn
    apply resolve_tvar_skip
    simp only [occurs_in] at hn
    intro hcontra
    rw [hcontra] at hn
    simp at hn
  · intro x' sid sty stail _ _ hn
    apply resolve_tvar_skip
    simp only [occurs_in] at hn
    intro hcontra
    rw [hcontra] at hn
    simp at hn
  · intro x' sid sty stail _ _ hn
    apply resolve_tvar_skip
    simp only [occurs_in] at hn
    intro hcontra
    rw [hcontra] at hn
    simp at hn
  · intro s' e ih hn
    simp only [resolve]
    simp only [occurs_in] at hn
    rw [ih hn]
  · intro s' es ih hn
    simp only [resolve]
    simp only [occurs_in] at hn
    rw [ih hn]
  · intro s' args ret iha ihr hn
    simp only [resolve]
    simp only [occurs_in] at hn
    rw [Bool.or_eq_false_iff] at hn
    rw [iha hn.1, ihr hn.2]
  · intro s' n xs ih hn
    simp only [resolve]
    simp only [occurs_in] at hn
    rw [ih hn]
  · intro t2 s' hvar hlist htuple hfun hcon hn
    cases t2 with
    | tint => simp only [resolve]
    | tbool => simp only [resolve]
    | tstr => simp only [resolve]
    | tunit => simp only [resolve]
    | tvar x2 => exact absurd rfl (hvar x2)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)

/-- the fast path is sound: ty_eq never equates distinct types.
    Composite types never take the fast path. -/
theorem ty_eq_sound (a b : Tyx) : ty_eq a b = true → a = b := by
  intro h
  cases a <;> cases b <;> simp only [ty_eq] at h <;> first
    | rfl
    | contradiction
    | (simp at h; subst h; rfl)
    | simp_all

/-- chain extension: if a resolves to the unassigned variable id under s,
    then appending the binding id ↦ ty at the bottom makes a resolve to
    ty itself. The scan never reaches the appended binding until the
    final variable, and intermediate chain steps are identical because
    bottom insertion does not shift existing positions. -/
theorem chain_ext (a : Tyx) (s : Subst) (id : Int) (ty : Tyx) :
    resolve a s = Tyx.tvar id → resolve a (insert_bottom id ty s) = ty := by
  refine resolve.induct
    (motive1 := fun _ _ => True)
    (motive2 := fun t s' => resolve t s' = Tyx.tvar id → resolve t (insert_bottom id ty s') = ty)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a s
  · intro s'
    trivial
  · intro s' h t2 _ _
    trivial
  · intro x' hn
    simp only [resolve] at hn
    have hx : x' = id := Tyx.tvar.injEq x' id ▸ hn
    subst hx
    simp only [insert_bottom, resolve]
    rw [resolve_sn]
    simp
  · intro x' sid sty stail hdec ih hn
    simp only [resolve] at hn
    rw [hdec] at hn
    simp only [insert_bottom, resolve]
    rw [hdec]
    exact ih hn
  · intro x' sid sty stail hdec ih hn
    simp only [resolve] at hn
    have hd : decide (x' = sid) = false := by
      cases h2 : decide (x' = sid) <;> simp_all
    rw [hd] at hn
    simp only [insert_bottom, resolve]
    rw [hd]
    exact ih hn
  · intro s' e ih hn
    simp only [resolve] at hn
    nomatch hn
  · intro s' es ih hn
    simp only [resolve] at hn
    nomatch hn
  · intro s' args ret iha ihr hn
    simp only [resolve] at hn
    nomatch hn
  · intro s' n xs ih hn
    simp only [resolve] at hn
    nomatch hn
  · intro t2 s' hvar hlist htuple hfun hcon hn
    cases t2 with
    | tint => simp only [resolve] at hn; nomatch hn
    | tbool => simp only [resolve] at hn; nomatch hn
    | tstr => simp only [resolve] at hn; nomatch hn
    | tunit => simp only [resolve] at hn; nomatch hn
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)

/-- singleton composition: resolution under a bottom-extended substitution
    equals resolution under the original substitution followed by resolution
    under the singleton. This is the algebraic crux of the soundness proof:
    scan-hit chains recurse identically because bottom insertion recurses
    into every tail, and the singleton catches exactly the variables that
    were unassigned before. -/
theorem resolve_compose (t : Tyx) (s : Subst) (id : Int) (ty : Tyx) :
    resolve t (insert_bottom id ty s) =
      resolve (resolve t s) (Subst.scons id ty Subst.snil) := by
  refine resolve.induct
    (motive1 := fun ts s' => resolve_list ts (insert_bottom id ty s') =
      resolve_list (resolve_list ts s') (Subst.scons id ty Subst.snil))
    (motive2 := fun t s' => resolve t (insert_bottom id ty s') =
      resolve (resolve t s') (Subst.scons id ty Subst.snil))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t s
  · intro s'
    simp only [resolve_list]
  · intro s' h t2 ih2 ih1
    simp only [resolve_list]
    rw [ih2, ih1]
  · intro x'
    simp only [insert_bottom, resolve]
  · intro x' sid sty stail hdec ih
    simp only [insert_bottom, resolve, hdec]
    exact ih
  · intro x' sid sty stail hdec ih
    have hd : decide (x' = sid) = false := by
      cases h2 : decide (x' = sid) <;> simp_all
    simp only [insert_bottom, resolve, hd]
    exact ih
  · intro s' e ih
    simp only [resolve]
    rw [ih]
  · intro s' es ih
    simp only [resolve]
    rw [ih]
  · intro s' args ret iha ihr
    simp only [resolve]
    rw [iha, ihr]
  · intro s' n xs ih
    simp only [resolve]
    rw [ih]
  · intro t2 s' hvar hlist htuple hfun hcon
    cases t2 with
    | tint => simp only [resolve]
    | tbool => simp only [resolve]
    | tstr => simp only [resolve]
    | tunit => simp only [resolve]
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)

/-- list version of singleton composition -/
theorem resolve_list_compose (ts : List Tyx) (s : Subst) (id : Int) (ty : Tyx) :
    resolve_list ts (insert_bottom id ty s) =
      resolve_list (resolve_list ts s) (Subst.scons id ty Subst.snil) := by
  refine resolve_list.induct
    (motive1 := fun ts s' => resolve_list ts (insert_bottom id ty s') =
      resolve_list (resolve_list ts s') (Subst.scons id ty Subst.snil))
    (motive2 := fun t s' => resolve t (insert_bottom id ty s') =
      resolve (resolve t s') (Subst.scons id ty Subst.snil))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ts s
  · intro s'
    simp only [resolve_list]
  · intro s' h t2 ih2 ih1
    simp only [resolve_list]
    rw [ih2, ih1]
  · intro x'
    simp only [insert_bottom, resolve]
  · intro x' sid sty stail hdec ih
    simp only [insert_bottom, resolve, hdec]
    exact ih
  · intro x' sid sty stail hdec ih
    have hd : decide (x' = sid) = false := by
      cases h2 : decide (x' = sid) <;> simp_all
    simp only [insert_bottom, resolve, hd]
    exact ih
  · intro s' e ih
    simp only [resolve]
    rw [ih]
  · intro s' es ih
    simp only [resolve]
    rw [ih]
  · intro s' args ret iha ihr
    simp only [resolve]
    rw [iha, ihr]
  · intro s' n xs ih
    simp only [resolve]
    rw [ih]
  · intro t2 s' hvar hlist htuple hfun hcon
    cases t2 with
    | tint => simp only [resolve]
    | tbool => simp only [resolve]
    | tstr => simp only [resolve]
    | tunit => simp only [resolve]
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)

/-- variables absent from a type are unaffected by the singleton binding:
    corollary of resolve_insert with an empty tail. -/
theorem resolve_occur_irrel (u : Tyx) (id : Int) (ty : Tyx)
    (h : occurs_in id u = false) :
    resolve u (Subst.scons id ty Subst.snil) = u := by
  rw [resolve_insert id ty u Subst.snil h]
  exact resolve_sn u

/-- occurs-check compositionality: appending id ↦ ty at the bottom does not
    change the resolution of any type whose resolution does not mention id.
    This is the b-side of the binding case. -/
theorem resolve_insert_irrel (t : Tyx) (s : Subst) (id : Int) (ty : Tyx)
    (h : occurs_in id (resolve t s) = false) :
    resolve t (insert_bottom id ty s) = resolve t s := by
  rw [resolve_compose]
  rw [resolve_insert id ty (resolve t s) Subst.snil h]
  exact resolve_sn (resolve t s)

/-- single-step extension preservation: an equation that holds under s
    still holds after appending any binding at the bottom — both sides
    compose through the same intermediate resolution. -/
theorem ext_step (x y : Tyx) (s : Subst) (id : Int) (ty : Tyx)
    (h : resolve x s = resolve y s) :
    resolve x (insert_bottom id ty s) = resolve y (insert_bottom id ty s) := by
  rw [resolve_compose, resolve_compose, h]

/-- list version of extension preservation -/
theorem ext_step_list (xs ys : List Tyx) (s : Subst) (id : Int) (ty : Tyx)
    (h : resolve_list xs s = resolve_list ys s) :
    resolve_list xs (insert_bottom id ty s) = resolve_list ys (insert_bottom id ty s) := by
  rw [resolve_list_compose, resolve_list_compose, h]

/-- substitution extension by bottom insertions: the invariant unify
    maintains as it threads the substitution through recursive calls. -/
inductive Extends : Subst → Subst → Prop where
  | refl : (s : Subst) → Extends s s
  | step : Extends s' s → (id : Int) → (ty : Tyx) → Extends (insert_bottom id ty s') s

theorem extends_trans {a b c : Subst} (hab : Extends a b) (hbc : Extends b c) :
    Extends a c := by
  induction hab with
  | refl => exact hbc
  | step h id ty ih => exact Extends.step (ih hbc) id ty

/-- extension preservation, general: resolution equations survive any
    sequence of bottom insertions. -/
theorem extends_preserve (x y : Tyx) (s s' : Subst)
    (hext : Extends s' s) (h : resolve x s = resolve y s) :
    resolve x s' = resolve y s' := by
  induction hext with
  | refl => exact h
  | step hstep id ty ih => exact ext_step x y _ id ty (ih h)

theorem extends_preserve_list (xs ys : List Tyx) (s s' : Subst)
    (hext : Extends s' s) (h : resolve_list xs s = resolve_list ys s) :
    resolve_list xs s' = resolve_list ys s' := by
  induction hext with
  | refl => exact h
  | step hstep id ty ih => exact ext_step_list xs ys _ id ty (ih h)

/-- unify only extends the substitution by bottom insertions; the
    conjunction with the pair-list version is proven simultaneously by
    induction on fuel — all recursive calls consume the same predecessor
    fuel, so one induction hypothesis covers every threading path. -/
theorem unify_extends (f : Fuel) :
    (∀ a b s s', unify a b s f = some s' → Extends s' s) ∧
    (∀ xs ys s s', unify_pair_list xs ys s f = some s' → Extends s' s) := by
  induction f with
  | fz =>
      constructor
      · intro a b s s' h
        simp only [unify] at h
        nomatch h
      · intro xs ys s s' h
        simp only [unify_pair_list] at h
        nomatch h
  | fs fp ih =>
      obtain ⟨ihu, ihp⟩ := ih
      constructor
      · intro a b s s' h
        simp only [unify] at h
        split at h
        · injection h with hs
          subst hs
          exact Extends.refl s
        · split at h
          · split at h
            · nomatch h
            · injection h with hs
              subst hs
              exact Extends.step (Extends.refl s) _ _
          · split at h
            · split at h
              · nomatch h
              · injection h with hs
                subst hs
                exact Extends.step (Extends.refl s) _ _
            · split at h
              · split at h
                · exact ihu _ _ _ _ h
                · nomatch h
              · split at h
                · exact ihp _ _ _ _ h
                · nomatch h
              · split at h
                · split at h
                  · rename_i ov hpair
                    exact extends_trans (ihu _ _ _ _ h) (ihp _ _ _ _ hpair)
                  · nomatch h
                · nomatch h
              · split at h
                · split at h
                  · exact ihp _ _ _ _ h
                  · nomatch h
                · nomatch h
              · nomatch h
      · intro xs ys s s' h
        simp only [unify_pair_list] at h
        split at h
        · split at h
          · injection h with hs
            subst hs
            exact Extends.refl s
          · nomatch h
        · split at h
          · nomatch h
          · split at h
            · rename_i ov hhead
              exact extends_trans (ihp _ _ _ _ h) (ihu _ _ _ _ hhead)
            · nomatch h

/-- v occurs in any binding type of the substitution -/
def subst_refs (v : Int) : Subst → Bool
  | Subst.snil => false
  | Subst.scons _ ty stail => occurs_in v ty || subst_refs v stail

/-- v is bound anywhere in the substitution -/
def bound_in (v : Int) : Subst → Bool
  | Subst.snil => false
  | Subst.scons sid _ stail => decide (v = sid) || bound_in v stail

/-- triangularity: the positional invariant scan-resolution needs.
    Reading the cons decomposition: deeper bindings must not reference the
    head variable (no back-references — references only point downward),
    and the head binding must not reference itself. -/
def triangular : Subst → Prop
  | Subst.snil => True
  | Subst.scons x ty stail =>
      triangular stail ∧ subst_refs x stail = false ∧ (∀ v, occurs_in v ty = true → v ≠ x)

/-- variables in resolution output come from the input type or from the
    substitution's binding types — resolution only rearranges, never invents.
    Triangularity-independent. -/
theorem vars_from (t : Tyx) (s : Subst) (v : Int) :
    occurs_in v (resolve t s) = true →
    occurs_in v t = true ∨ subst_refs v s = true := by
  refine resolve.induct
    (motive1 := fun ts s' => occurs_in_list v (resolve_list ts s') = true →
      occurs_in_list v ts = true ∨ subst_refs v s' = true)
    (motive2 := fun t s' => occurs_in v (resolve t s') = true →
      occurs_in v t = true ∨ subst_refs v s' = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t s
  · intro s' h
    simp only [resolve_list] at h
    nomatch h
  · intro s' h2 t2 ih2 ih1 hocc
    simp only [resolve_list, occurs_in_list, Bool.or_eq_true_iff] at hocc
    cases hocc with
    | inl hh =>
        have := ih2 hh
        cases this with
        | inl hl => exact Or.inl (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inl hl)
        | inr hr => exact Or.inr hr
    | inr hh =>
        have := ih1 hh
        cases this with
        | inl hl => exact Or.inl (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inr hl)
        | inr hr => exact Or.inr hr
  · intro x' hocc
    simp only [resolve] at hocc
    exact Or.inl hocc
  · intro x' sid sty stail hdec ih hocc
    simp only [resolve, hdec] at hocc
    have := ih hocc
    cases this with
    | inl hl =>
        exact Or.inr (by simp only [subst_refs, Bool.or_eq_true_iff]; exact Or.inl hl)
    | inr hr =>
        exact Or.inr (by simp only [subst_refs, Bool.or_eq_true_iff]; exact Or.inr hr)
  · intro x' sid sty stail hdec ih hocc
    have hd : decide (x' = sid) = false := by
      cases h2 : decide (x' = sid) <;> simp_all
    simp only [resolve, hd] at hocc
    have := ih hocc
    cases this with
    | inl hl => exact Or.inl hl
    | inr hr =>
        exact Or.inr (by simp only [subst_refs, Bool.or_eq_true_iff]; exact Or.inr hr)
  · intro s' e ih hocc
    simp only [resolve] at hocc
    have := ih hocc
    cases this with
    | inl hl => exact Or.inl hl
    | inr hr => exact Or.inr hr
  · intro s' es ih hocc
    simp only [resolve] at hocc
    have := ih hocc
    cases this with
    | inl hl => exact Or.inl hl
    | inr hr => exact Or.inr hr
  · intro s' args ret iha ihr hocc
    simp only [resolve, occurs_in, Bool.or_eq_true_iff] at hocc
    cases hocc with
    | inl hh =>
        have := iha hh
        cases this with
        | inl hl => exact Or.inl (by simp only [occurs_in, Bool.or_eq_true_iff]; exact Or.inl hl)
        | inr hr => exact Or.inr hr
    | inr hh =>
        have := ihr hh
        cases this with
        | inl hl => exact Or.inl (by simp only [occurs_in, Bool.or_eq_true_iff]; exact Or.inr hl)
        | inr hr => exact Or.inr hr
  · intro s' n xs ih hocc
    simp only [resolve] at hocc
    have := ih hocc
    cases this with
    | inl hl => exact Or.inl hl
    | inr hr => exact Or.inr hr
  · intro t2 s' hvar hlist htuple hfun hcon hocc
    cases t2 with
    | tint => simp only [resolve] at hocc; nomatch hocc
    | tbool => simp only [resolve] at hocc; nomatch hocc
    | tstr => simp only [resolve] at hocc; nomatch hocc
    | tunit => simp only [resolve] at hocc; nomatch hocc
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)

/-- resolution output variables are globally unbound under triangularity:
    if v occurs in resolve t s, then v is not bound anywhere in s.
    This is the key property making scan-resolution well-behaved. -/
theorem output_vars_unbound (t : Tyx) (s : Subst) (htri : triangular s) (v : Int) :
    occurs_in v (resolve t s) = true → bound_in v s = false := by
  refine resolve.induct
    (motive1 := fun ts s' => triangular s' → occurs_in_list v (resolve_list ts s') = true →
      bound_in v s' = false)
    (motive2 := fun t s' => triangular s' → occurs_in v (resolve t s') = true →
      bound_in v s' = false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t s htri
  · intro s' _ hocc
    simp only [resolve_list] at hocc
    nomatch hocc
  · intro s' h2 t2 ih2 ih1 htri hocc
    simp only [resolve_list, occurs_in_list, Bool.or_eq_true_iff] at hocc
    cases hocc with
    | inl hh => exact ih2 htri hh
    | inr hh => exact ih1 htri hh
  · intro x' _ hocc
    rfl
  · intro x' sid sty stail hdec ih htri hocc
    obtain ⟨htri_tail, hrefs, hself⟩ := htri
    simp only [resolve, hdec] at hocc
    simp only [bound_in, Bool.or_eq_false_iff]
    refine ⟨?_, ih htri_tail hocc⟩
    cases hdec2 : decide (v = sid) with
    | false => rfl
    | true =>
        have hvs : v = sid := of_decide_eq_true hdec2
        have hxs : x' = sid := of_decide_eq_true hdec
        rw [hvs] at hocc
        have hf := vars_from sty stail sid hocc
        cases hf with
        | inl hl =>
            exact absurd rfl (hself sid hl)
        | inr hr =>
            rw [hrefs] at hr
            nomatch hr
  · intro x' sid sty stail hdec ih htri hocc
    obtain ⟨htri_tail, hrefs, hself⟩ := htri
    have hd : decide (x' = sid) = false := by
      cases h2 : decide (x' = sid) <;> simp_all
    simp only [resolve] at hocc
    rw [hd] at hocc
    simp only [bound_in, Bool.or_eq_false_iff]
    refine ⟨?_, ih htri_tail hocc⟩
    cases hdec2 : decide (v = sid) with
    | false => rfl
    | true =>
        have hvs : v = sid := of_decide_eq_true hdec2
        have hf := vars_from (Tyx.tvar x') stail v hocc
        cases hf with
        | inl hl =>
            simp only [occurs_in] at hl
            have hvx : v = x' := of_decide_eq_true hl
            have hxv : x' = v := hvx.symm
            rw [hxv, hvs] at hd
            simp at hd
        | inr hr =>
            rw [hvs, hrefs] at hr
            nomatch hr
  · intro s' e ih htri hocc
    simp only [resolve, occurs_in] at hocc
    exact ih htri hocc
  · intro s' es ih htri hocc
    simp only [resolve, occurs_in] at hocc
    exact ih htri hocc
  · intro s' args ret iha ihr htri hocc
    simp only [resolve, occurs_in, Bool.or_eq_true_iff] at hocc
    cases hocc with
    | inl hh => exact iha htri hh
    | inr hh => exact ihr htri hh
  · intro s' n xs ih htri hocc
    simp only [resolve, occurs_in] at hocc
    exact ih htri hocc
  · intro t2 s' hvar hlist htuple hfun hcon htri hocc
    cases t2 with
    | tint => simp only [resolve, occurs_in] at hocc; nomatch hocc
    | tbool => simp only [resolve, occurs_in] at hocc; nomatch hocc
    | tstr => simp only [resolve, occurs_in] at hocc; nomatch hocc
    | tunit => simp only [resolve, occurs_in] at hocc; nomatch hocc
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)

/-- a type whose variables are all unbound in s is a fixed point of
    resolution: every variable scan misses and composites recurse. -/
theorem resolve_unbound_fixed (u : Tyx) (s : Subst)
    (h : ∀ v, occurs_in v u = true → bound_in v s = false) :
    resolve u s = u := by
  refine resolve.induct
    (motive1 := fun ts s' => (∀ v, occurs_in_list v ts = true → bound_in v s' = false) →
      resolve_list ts s' = ts)
    (motive2 := fun t s' => (∀ v, occurs_in v t = true → bound_in v s' = false) →
      resolve t s' = t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u s h
  · intro s' _
    simp only [resolve_list]
  · intro s' h2 t2 ih2 ih1 hh
    simp only [resolve_list]
    have hh2 : ∀ v, occurs_in v h2 = true → bound_in v s' = false := by
      intro v hv
      apply hh
      simp only [occurs_in_list, Bool.or_eq_true_iff]
      exact Or.inl hv
    have hh1 : ∀ v, occurs_in_list v t2 = true → bound_in v s' = false := by
      intro v hv
      apply hh
      simp only [occurs_in_list, Bool.or_eq_true_iff]
      exact Or.inr hv
    rw [ih2 hh2, ih1 hh1]
  · intro x' hh
    simp only [resolve]
  · intro x' sid sty stail hdec ih hh
    have hb := hh x' (by simp [occurs_in])
    simp only [bound_in, Bool.or_eq_false_iff] at hb
    rw [hdec] at hb
    simp at hb
  · intro x' sid sty stail hdec ih hh
    simp only [resolve]
    have hb := hh x' (by simp [occurs_in])
    simp only [bound_in, Bool.or_eq_false_iff] at hb
    rw [hb.1]
    exact ih (by
      intro v hv
      have hbv := hh v hv
      simp only [bound_in, Bool.or_eq_false_iff] at hbv
      exact hbv.2)
  · intro s' e ih hh
    simp only [resolve]
    rw [ih]
    intro v hv
    apply hh
    simp only [occurs_in]
    exact hv
  · intro s' es ih hh
    simp only [resolve]
    rw [ih]
    intro v hv
    apply hh
    simp only [occurs_in]
    exact hv
  · intro s' args ret iha ihr hh
    simp only [resolve]
    have hha : ∀ v, occurs_in_list v args = true → bound_in v s' = false := by
      intro v hv
      apply hh
      simp only [occurs_in, Bool.or_eq_true_iff]
      exact Or.inl hv
    have hhr : ∀ v, occurs_in v ret = true → bound_in v s' = false := by
      intro v hv
      apply hh
      simp only [occurs_in, Bool.or_eq_true_iff]
      exact Or.inr hv
    rw [iha hha, ihr hhr]
  · intro s' n xs ih hh
    simp only [resolve]
    rw [ih]
    intro v hv
    apply hh
    simp only [occurs_in]
    exact hv
  · intro t2 s' hvar hlist htuple hfun hcon hh
    cases t2 with
    | tint => simp only [resolve]
    | tbool => simp only [resolve]
    | tstr => simp only [resolve]
    | tunit => simp only [resolve]
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)

/-- resolution is idempotent under triangularity: output variables are
    globally unbound, so rescanning changes nothing. -/
theorem resolve_idem (a : Tyx) (s : Subst) (htri : triangular s) :
    resolve (resolve a s) s = resolve a s :=
  resolve_unbound_fixed (resolve a s) s (output_vars_unbound a s htri)

/-- re-resolution identity under triangularity: extending the substitution
    and resolving in one pass equals resolving in two stages. The base case
    is idempotence; each step is pure singleton-composition algebra, which
    is unconditional. -/
theorem reresolve (a : Tyx) (s s' : Subst) (hext : Extends s' s) :
    triangular s → resolve a s' = resolve (resolve a s) s' := by
  induction hext with
  | refl =>
      intro htri
      exact (resolve_idem a _ htri).symm
  | step hstep id ty ih =>
      intro htri
      rw [resolve_compose a _ id ty, resolve_compose (resolve a _) _ id ty, ih htri]

/-- triangularity is preserved by bottom-insertion of a fully-resolved
    binding whose variables are unbound and which passes the occurs check -/
theorem triangular_insert (s : Subst) (id : Int) (ty : Tyx)
    (htri : triangular s)
    (hunbound : ∀ v, occurs_in v ty = true → bound_in v s = false)
    (hself : occurs_in id ty = false) :
    triangular (insert_bottom id ty s) := by
  sorry

/-- the main soundness theorem: whenever fuelled unification succeeds, both
    input types resolve to the same type under the extended substitution.
    Proven simultaneously with the pair-list version by induction on fuel. -/
theorem unify_sound (f : Fuel) :
    (∀ a b s s', unify a b s f = some s' → resolve a s' = resolve b s') ∧
    (∀ xs ys s s', unify_pair_list xs ys s f = some s' →
      resolve_list xs s' = resolve_list ys s') := by
  induction f with
  | fz =>
      constructor
      · intro a b s s' h
        simp only [unify] at h
        nomatch h
      · intro xs ys s s' h
        simp only [unify_pair_list] at h
        nomatch h
  | fs fp ih =>
      obtain ⟨ihu, ihp⟩ := ih
      constructor
      · intro a b s s' h
        simp only [unify] at h
        split at h
        · rename_i heq
          injection h with hs
          subst hs
          exact ty_eq_sound _ _ heq
        · split at h
          · rename_i x bt hra
            split at h
            · nomatch h
            · rename_i hocc
              injection h with hs
              subst hs
              have ha : resolve a (insert_bottom bt (resolve b s) s) = resolve b s :=
                chain_ext a s bt (resolve b s) hra
              have hb : resolve b (insert_bottom bt (resolve b s) s) = resolve b s :=
                resolve_insert_irrel b s bt (resolve b s) (Bool.not_eq_true _ ▸ hocc)
              rw [ha, hb]
          · rename_i hnotvar
            split at h
            · rename_i x bt hrb
              split at h
              · nomatch h
              · rename_i hocc
                injection h with hs
                subst hs
                have hb : resolve b (insert_bottom bt (resolve a s) s) = resolve a s :=
                  chain_ext b s bt (resolve a s) hrb
                have ha : resolve a (insert_bottom bt (resolve a s) s) = resolve a s :=
                  resolve_insert_irrel a s bt (resolve a s) (Bool.not_eq_true _ ▸ hocc)
                rw [ha, hb]
            · sorry
      · intro xs ys s s' h
        sorry

end Unify
