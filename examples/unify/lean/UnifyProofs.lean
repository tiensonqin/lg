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

/-- subst_refs decomposes over bottom insertion: the appended binding type
    contributes its variables -/
theorem subst_refs_insert (v id : Int) (ty : Tyx) (s : Subst) :
    subst_refs v (insert_bottom id ty s) = (subst_refs v s || occurs_in v ty) := by
  induction s with
  | snil => simp only [insert_bottom, subst_refs, Bool.false_or, Bool.or_false]
  | scons x xty stail ih =>
      simp only [insert_bottom, subst_refs, ih]
      rw [Bool.or_assoc]

/-- triangularity is preserved by bottom-insertion of a fully-resolved
    binding whose variables are unbound and which passes the occurs check -/
theorem triangular_insert (s : Subst) (id : Int) (ty : Tyx)
    (htri : triangular s)
    (hunbound : ∀ v, occurs_in v ty = true → bound_in v s = false)
    (hself : occurs_in id ty = false) :
    triangular (insert_bottom id ty s) := by
  induction s with
  | snil =>
      simp only [insert_bottom, triangular]
      refine ⟨trivial, rfl, ?_⟩
      intro v hv hvid
      subst hvid
      rw [hv] at hself
      simp at hself
  | scons x xty stail ih =>
      obtain ⟨htri_tail, hrefs, hselfx⟩ := htri
      simp only [insert_bottom, triangular]
      have htail : triangular (insert_bottom id ty stail) := ih htri_tail (by
        intro v hv
        have hb := hunbound v hv
        simp only [bound_in, Bool.or_eq_false_iff] at hb
        exact hb.2)
      refine ⟨htail, ?_, ?_⟩
      · rw [subst_refs_insert, hrefs, Bool.false_or]
        cases hocc : occurs_in x ty with
        | false => rfl
        | true =>
            have hb := hunbound x hocc
            simp only [bound_in, Bool.or_eq_false_iff] at hb
            simp at hb
      · exact hselfx

/-- list version of the re-resolution identity -/
theorem reresolve_list (ts : List Tyx) (s s' : Subst) (hext : Extends s' s) :
    triangular s → resolve_list ts s' = resolve_list (resolve_list ts s) s' := by
  induction ts with
  | nil => intro; simp only [resolve_list]
  | cons hd tl ih =>
      intro htri
      simp only [resolve_list]
      rw [reresolve hd s s' hext htri, ih htri]

/-- unification preserves triangularity: bindings are inserted only for
    variables whose resolution passed the occurs check, and the inserted
    type is fully resolved so its variables are globally unbound. -/
theorem unify_triangular (f : Fuel) :
    (∀ a b s s', triangular s → unify a b s f = some s' → triangular s') ∧
    (∀ xs ys s s', triangular s → unify_pair_list xs ys s f = some s' → triangular s') := by
  induction f with
  | fz =>
      constructor
      · intro a b s s' htri h
        simp only [unify] at h
        nomatch h
      · intro xs ys s s' htri h
        simp only [unify_pair_list] at h
        nomatch h
  | fs fp ih =>
      obtain ⟨ihu, ihp⟩ := ih
      constructor
      · intro a b s s' htri h
        simp only [unify] at h
        split at h
        · injection h with hs
          subst hs
          exact htri
        · split at h
          · rename_i x bt hra
            split at h
            · nomatch h
            · rename_i hocc
              injection h with hs
              subst hs
              exact triangular_insert s bt (resolve b s) htri
                (fun v hv => output_vars_unbound b s htri v hv)
                (Bool.not_eq_true _ ▸ hocc)
          · rename_i hnotvar
            split at h
            · rename_i x bt hrb
              split at h
              · nomatch h
              · rename_i hocc
                injection h with hs
                subst hs
                exact triangular_insert s bt (resolve a s) htri
                  (fun v hv => output_vars_unbound a s htri v hv)
                  (Bool.not_eq_true _ ▸ hocc)
            · split at h
              · split at h
                · exact ihu _ _ _ _ htri h
                · nomatch h
              · split at h
                · exact ihp _ _ _ _ htri h
                · nomatch h
              · split at h
                · split at h
                  · rename_i ov hpair
                    rename_i aa ra2 ab rb2 hra2 hrb2
                    exact ihu _ _ _ _ (ihp _ _ _ _ htri hpair) h
                  · nomatch h
                · nomatch h
              · split at h
                · split at h
                  · exact ihp _ _ _ _ htri h
                  · nomatch h
                · nomatch h
              · nomatch h
      · intro xs ys s s' htri h
        simp only [unify_pair_list] at h
        split at h
        · split at h
          · injection h with hs
            subst hs
            exact htri
          · nomatch h
        · split at h
          · nomatch h
          · split at h
            · rename_i ov hhead
              exact ihp _ _ _ _ (ihu _ _ _ _ htri hhead) h
            · nomatch h

/-- the main soundness theorem: whenever fuelled unification succeeds on a
    triangular substitution, both input types resolve to the same type under
    the extended substitution. Proven simultaneously with the pair-list
    version by induction on fuel. -/
theorem unify_sound (f : Fuel) :
    (∀ a b s s', triangular s → unify a b s f = some s' → resolve a s' = resolve b s') ∧
    (∀ xs ys s s', triangular s → unify_pair_list xs ys s f = some s' →
      resolve_list xs s' = resolve_list ys s') := by
  induction f with
  | fz =>
      constructor
      · intro a b s s' htri h
        simp only [unify] at h
        nomatch h
      · intro xs ys s s' htri h
        simp only [unify_pair_list] at h
        nomatch h
  | fs fp ih =>
      obtain ⟨ihu, ihp⟩ := ih
      constructor
      · intro a b s s' htri h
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
            · split at h
              · rename_i ea hra
                split at h
                · rename_i eb hrb
                  have hext : Extends s' s := (unify_extends fp).1 ea eb s s' h
                  have hr1 : resolve a s' = Tyx.tlist (resolve ea s') := by
                    rw [reresolve a s s' hext htri, hra]
                    simp only [resolve]
                  have hr2 : resolve b s' = Tyx.tlist (resolve eb s') := by
                    rw [reresolve b s s' hext htri, hrb]
                    simp only [resolve]
                  rw [hr1, hr2, ihu ea eb s s' htri h]
                · nomatch h
              · rename_i xa hra
                split at h
                · rename_i xb hrb
                  have hext : Extends s' s := (unify_extends fp).2 xa xb s s' h
                  have hr1 : resolve a s' = Tyx.ttuple (resolve_list xa s') := by
                    rw [reresolve a s s' hext htri, hra]
                    simp only [resolve]
                  have hr2 : resolve b s' = Tyx.ttuple (resolve_list xb s') := by
                    rw [reresolve b s s' hext htri, hrb]
                    simp only [resolve]
                  rw [hr1, hr2, ihp xa xb s s' htri h]
                · nomatch h
              · rename_i aa ra2 hra
                split at h
                · rename_i ab rb2 hrb
                  split at h
                  · rename_i ov hpair
                    have htri_ov : triangular ov := (unify_triangular fp).2 aa ab s ov htri hpair
                    have hext_ov : Extends ov s := (unify_extends fp).2 aa ab s ov hpair
                    have hext_s'ov : Extends s' ov := (unify_extends fp).1 ra2 rb2 ov s' h
                    have hext : Extends s' s := extends_trans hext_s'ov hext_ov
                    have hr1 : resolve a s' = Tyx.tfun (resolve_list aa s') (resolve ra2 s') := by
                      rw [reresolve a s s' hext htri, hra]
                      simp only [resolve]
                    have hr2 : resolve b s' = Tyx.tfun (resolve_list ab s') (resolve rb2 s') := by
                      rw [reresolve b s s' hext htri, hrb]
                      simp only [resolve]
                    have hret : resolve ra2 s' = resolve rb2 s' := ihu ra2 rb2 ov s' htri_ov h
                    have hargs2 : resolve_list aa ov = resolve_list ab ov := ihp aa ab s ov htri hpair
                    have hargs : resolve_list aa s' = resolve_list ab s' :=
                      extends_preserve_list aa ab ov s' hext_s'ov hargs2
                    rw [hr1, hr2, hargs, hret]
                  · nomatch h
                · nomatch h
              · rename_i na xa hra
                split at h
                · rename_i nb xb hrb
                  split at h
                  · have hext : Extends s' s := (unify_extends fp).2 xa xb s s' h
                    have hr1 : resolve a s' = Tyx.tcon na (resolve_list xa s') := by
                      rw [reresolve a s s' hext htri, hra]
                      simp only [resolve]
                    have hr2 : resolve b s' = Tyx.tcon nb (resolve_list xb s') := by
                      rw [reresolve b s s' hext htri, hrb]
                      simp only [resolve]
                    rename_i hname
                    have hn : na = nb := of_decide_eq_true hname
                    rw [hr1, hr2, hn, ihp xa xb s s' htri h]
                  · nomatch h
                · nomatch h
              · nomatch h
      · intro xs ys s s' htri h
        simp only [unify_pair_list] at h
        split at h
        · split at h
          · injection h with hs
            subst hs
            rfl
          · nomatch h
        · split at h
          · nomatch h
          · split at h
            · rename_i ov hhead
              have htri_ov : triangular ov := (unify_triangular fp).1 _ _ s ov htri hhead
              have hext_s'ov : Extends s' ov := (unify_extends fp).2 _ _ ov s' h
              have hhead2 : resolve _ ov = resolve _ ov := ihu _ _ s ov htri hhead
              have hheadlift := extends_preserve _ _ ov s' hext_s'ov hhead2
              have htail : resolve_list _ s' = resolve_list _ s' := ihp _ _ ov s' htri_ov h
              simp only [resolve_list]
              rw [hheadlift, htail]
            · nomatch h

/- ---------- scheme layer proofs ---------- -/

/-- instantiation with empty quantified variables is the identity:
    structural single-pass renaming with an empty substitution -/
theorem rename_apply_sn (t : Tyx) : rename_apply Subst.snil t = t := by
  refine rename_apply.induct Subst.snil
    (motive_1 := fun ts => rename_apply_list Subst.snil ts = ts)
    (motive_2 := fun t => rename_apply Subst.snil t = t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x ov hlook
    simp only [subst_lookup] at hlook
    nomatch hlook
  · intro x hlook
    simp only [rename_apply, hlook]
  · intro e ih
    simp only [rename_apply, ih]
  · intro es ih
    simp only [rename_apply, ih]
  · intro args ret iha ihr
    simp only [rename_apply, iha, ihr]
  · intro n xs ih
    simp only [rename_apply, ih]
  · intro t2 hvar hlist htuple hfun hcon
    cases t2 with
    | tint => rfl
    | tbool => rfl
    | tstr => rfl
    | tunit => rfl
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)
  · rfl
  · intro h2 t2 ih2 ih1
    simp only [rename_apply_list, ih2, ih1]

theorem instantiate_mono (body : Tyx) (counter : Int) :
    instantiate (Scheme.mk_scheme [] body) counter = Inst_result.mk_inst body counter := by
  simp only [instantiate, build_renaming]
  rw [rename_apply_sn]

/-- counter arithmetic: the final counter advances by exactly the number
    of quantified variables -/
theorem build_renaming_next (xs : List Int) (c : Int) (rs : Subst) (rn : Int)
    (h : build_renaming xs c = Renaming.mk_renaming rs rn) :
    rn = c + xs.length := by
  induction xs generalizing c rs rn with
  | nil =>
      simp only [build_renaming] at h
      injection h with h1 h2
      subst h2
      simp
  | cons hd tl ih =>
      cases hrec : build_renaming tl (c + 1) with
      | mk_renaming rs2 rn2 =>
          have hih := ih (c + 1) rs2 rn2 hrec
          simp only [build_renaming, hrec] at h
          injection h with h1 h2
          subst h2
          rw [hih]
          simp [List.length]
          omega

/-- positional correctness: the head variable maps to the counter value -/
theorem build_renaming_lookup_head (hd : Int) (tl : List Int) (c : Int) (rs : Subst) (rn : Int)
    (h : build_renaming (hd :: tl) c = Renaming.mk_renaming rs rn) :
    subst_lookup hd rs = some (Tyx.tvar c) := by
  cases hrec : build_renaming tl (c + 1) with
  | mk_renaming rs2 rn2 =>
      simp only [build_renaming, hrec] at h
      injection h with h1 h2
      subst h1
      simp only [subst_lookup]
      simp

/-- freshness: every fresh id ASSIGNED by the renaming lies in
    [counter, next) — variables introduced by instantiation cannot collide
    with anything below the start counter. The keys (quantified var ids)
    are irrelevant; it is the values that are fresh. -/
theorem build_renaming_fresh (xs : List Int) (c : Int) (rs : Subst) (rn : Int) (k v : Int)
    (h : build_renaming xs c = Renaming.mk_renaming rs rn)
    (hlook : subst_lookup k rs = some (Tyx.tvar v)) :
    c ≤ v ∧ v < rn := by
  induction xs generalizing c rs rn with
  | nil =>
      simp only [build_renaming] at h
      injection h with h1 h2
      subst h1
      simp only [subst_lookup] at hlook
      nomatch hlook
  | cons hd tl ih =>
      cases hrec : build_renaming tl (c + 1) with
      | mk_renaming rs2 rn2 =>
          simp only [build_renaming, hrec] at h
          injection h with h1 h2
          subst h1
          subst h2
          have hnext := build_renaming_next tl (c + 1) rs2 rn2 hrec
          simp only [subst_lookup] at hlook
          split at hlook
          · rename_i hdec
            injection hlook with hv
            injection hv with hvv
            subst hvv
            constructor
            · exact Int.le_refl c
            · rw [hnext]
              omega
          · rename_i hdec
            obtain ⟨ihl, ihr⟩ := ih (c + 1) rs2 rn2 hrec hlook
            omega


/-- a lookup hit means the binding type sits inside the substitution, so
    its variables count as substitution references -/
theorem subst_lookup_refs (s : Subst) (k : Int) (t : Tyx) (v : Int)
    (hlook : subst_lookup k s = some t) (hocc : occurs_in v t = true) :
    subst_refs v s = true := by
  induction s with
  | snil =>
      simp only [subst_lookup] at hlook
      nomatch hlook
  | scons sid sty stail ih =>
      simp only [subst_lookup] at hlook
      simp only [subst_refs, Bool.or_eq_true_iff]
      split at hlook
      · injection hlook with hh
        subst hh
        exact Or.inl hocc
      · exact Or.inr (ih hlook)

/-- variables in a structurally renamed type come from the input type or
    from the renaming substitution's binding types — the rename-apply
    analogue of vars_from, much simpler because application is single-pass -/
theorem rename_vars_from (t : Tyx) (s : Subst) (v : Int) :
    occurs_in v (rename_apply s t) = true →
    occurs_in v t = true ∨ subst_refs v s = true := by
  refine rename_apply.induct s
    (motive_1 := fun ts => occurs_in_list v (rename_apply_list s ts) = true →
      occurs_in_list v ts = true ∨ subst_refs v s = true)
    (motive_2 := fun t => occurs_in v (rename_apply s t) = true →
      occurs_in v t = true ∨ subst_refs v s = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x ov hlook hocc
    simp only [rename_apply, hlook] at hocc
    exact Or.inr (subst_lookup_refs s x ov v hlook hocc)
  · intro x hlook hocc
    simp only [rename_apply, hlook] at hocc
    exact Or.inl hocc
  · intro e ih hocc
    simp only [rename_apply] at hocc
    have := ih hocc
    cases this with
    | inl hl => exact Or.inl hl
    | inr hr => exact Or.inr hr
  · intro es ih hocc
    simp only [rename_apply] at hocc
    have := ih hocc
    cases this with
    | inl hl => exact Or.inl hl
    | inr hr => exact Or.inr hr
  · intro args ret iha ihr hocc
    simp only [rename_apply, occurs_in, Bool.or_eq_true_iff] at hocc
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
  · intro n xs ih hocc
    simp only [rename_apply] at hocc
    have := ih hocc
    cases this with
    | inl hl => exact Or.inl hl
    | inr hr => exact Or.inr hr
  · intro t2 hvar hlist htuple hfun hcon hocc
    cases t2 with
    | tint => simp only [rename_apply, occurs_in] at hocc; nomatch hocc
    | tbool => simp only [rename_apply, occurs_in] at hocc; nomatch hocc
    | tstr => simp only [rename_apply, occurs_in] at hocc; nomatch hocc
    | tunit => simp only [rename_apply, occurs_in] at hocc; nomatch hocc
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)
  · intro hocc
    simp only [rename_apply_list] at hocc
    nomatch hocc
  · intro h2 t2 ih2 ih1 hocc
    simp only [rename_apply_list, occurs_in_list, Bool.or_eq_true_iff] at hocc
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

/-- any variable referenced by a build-renaming substitution is one of the
    fresh ids it assigned — binding types are exactly the fresh tvars -/
theorem renaming_refs_fresh (xs : List Int) (c : Int) (rs : Subst) (rn : Int) (v : Int)
    (h : build_renaming xs c = Renaming.mk_renaming rs rn)
    (hrefs : subst_refs v rs = true) :
    c ≤ v ∧ v < rn := by
  induction xs generalizing c rs rn with
  | nil =>
      simp only [build_renaming] at h
      injection h with h1 h2
      subst h1
      simp only [subst_refs] at hrefs
      nomatch hrefs
  | cons hd tl ih =>
      cases hrec : build_renaming tl (c + 1) with
      | mk_renaming rs2 rn2 =>
          simp only [build_renaming, hrec] at h
          injection h with h1 h2
          subst h1
          subst h2
          have hnext := build_renaming_next tl (c + 1) rs2 rn2 hrec
          simp only [subst_refs, Bool.or_eq_true_iff] at hrefs
          cases hrefs with
          | inl hl =>
              simp only [occurs_in] at hl
              have hv : v = c := of_decide_eq_true hl
              rw [hv]
              constructor
              · exact Int.le_refl c
              · rw [hnext]
                omega
          | inr hr =>
              obtain ⟨ihl, ihr⟩ := ih (c + 1) rs2 rn2 hrec hr
              omega

/-- capstone: variables in instantiated output either were already in the
    scheme body or are fresh — instantiation never captures and never
    invents variables outside [counter, next) -/
theorem instantiate_output_vars (svars : List Int) (body : Tyx) (counter next : Int)
    (itype : Tyx) (v : Int)
    (h : instantiate (Scheme.mk_scheme svars body) counter = Inst_result.mk_inst itype next)
    (hocc : occurs_in v itype = true) :
    occurs_in v body = true ∨ (counter ≤ v ∧ v < next) := by
  cases hbr : build_renaming svars counter with
  | mk_renaming rs2 rn2 =>
      simp only [instantiate, hbr] at h
      injection h with hity hnext
      subst hity
      subst hnext
      have := rename_vars_from body rs2 v hocc
      cases this with
      | inl hl => exact Or.inl hl
      | inr hr => exact Or.inr (renaming_refs_fresh svars counter rs2 rn2 v hbr hr)

/- ---------- instantiation/substitution commutation ---------- -/

/-- apply a function to every binding type in a substitution, keys
    unchanged — spec-level operation for the commutation theorem, no
    production counterpart (the renaming update exists only in proofs) -/
def map_vals (f : Tyx → Tyx) : Subst → Subst
  | Subst.snil => Subst.snil
  | Subst.scons sid sty stail => Subst.scons sid (f sty) (map_vals f stail)

/-- lookup commutes with map_vals as an option map — keys unchanged,
    values transformed -/
theorem map_vals_lookup (f : Tyx → Tyx) (s : Subst) (k : Int) :
    subst_lookup k (map_vals f s) = (subst_lookup k s).map f := by
  induction s with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [map_vals, subst_lookup]
      split
      · rfl
      · exact ih

/-- keys absent from a substitution mean lookups miss -/
theorem not_bound_lookup_none (s : Subst) (k : Int)
    (h : bound_in k s = false) :
    subst_lookup k s = none := by
  induction s with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [bound_in, Bool.or_eq_false_iff] at h
      simp only [subst_lookup]
      split
      · rename_i hd
        have hsym : k = sid := (of_decide_eq_true hd).symm
        rw [hsym] at h
        simp at h
      · exact ih h.2

/-- renaming a type that mentions no keys is the identity -/
theorem rename_apply_no_keys (t : Tyx) (rs : Subst)
    (h : ∀ x, occurs_in x t = true → subst_lookup x rs = none) :
    rename_apply rs t = t := by
  refine rename_apply.induct rs
    (motive_1 := fun ts => (∀ x, occurs_in_list x ts = true → subst_lookup x rs = none) →
      rename_apply_list rs ts = ts)
    (motive_2 := fun t => (∀ x, occurs_in x t = true → subst_lookup x rs = none) →
      rename_apply rs t = t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t h
  · intro x ov hlook hh
    have := hh x (by simp [occurs_in])
    rw [this] at hlook
    nomatch hlook
  · intro x hlook hh
    simp only [rename_apply, hlook]
  · intro e ih hh
    simp only [rename_apply]
    rw [ih]
    intro v hv
    apply hh
    simp only [occurs_in]
    exact hv
  · intro es ih hh
    simp only [rename_apply]
    rw [ih]
    intro v hv
    apply hh
    simp only [occurs_in]
    exact hv
  · intro args ret iha ihr hh
    simp only [rename_apply]
    have hha : ∀ x, occurs_in_list x args = true → subst_lookup x rs = none := by
      intro x hx
      apply hh
      simp only [occurs_in, Bool.or_eq_true_iff]
      exact Or.inl hx
    have hhr : ∀ x, occurs_in x ret = true → subst_lookup x rs = none := by
      intro x hx
      apply hh
      simp only [occurs_in, Bool.or_eq_true_iff]
      exact Or.inr hx
    rw [iha hha, ihr hhr]
  · intro n xs ih hh
    simp only [rename_apply]
    rw [ih]
    intro v hv
    apply hh
    simp only [occurs_in]
    exact hv
  · intro t2 hvar hlist htuple hfun hcon hh
    cases t2 with
    | tint => rfl
    | tbool => rfl
    | tstr => rfl
    | tunit => rfl
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)
  · intro hh
    rfl
  · intro h2 t2 ih2 ih1 hh
    simp only [rename_apply_list]
    have hh2 : ∀ x, occurs_in x h2 = true → subst_lookup x rs = none := by
      intro x hx
      apply hh
      simp only [occurs_in_list, Bool.or_eq_true_iff]
      exact Or.inl hx
    have hh1 : ∀ x, occurs_in_list x t2 = true → subst_lookup x rs = none := by
      intro x hx
      apply hh
      simp only [occurs_in_list, Bool.or_eq_true_iff]
      exact Or.inr hx
    rw [ih2 hh2, ih1 hh1]

/-- scan miss: a variable unbound in the substitution resolves to itself -/
theorem resolve_unbound_self (x : Int) (σ : Subst) (h : bound_in x σ = false) :
    resolve (Tyx.tvar x) σ = Tyx.tvar x := by
  induction σ with
  | snil => simp only [resolve]
  | scons id ty rest ih =>
      simp only [bound_in, Bool.or_eq_false_iff] at h
      have hne : x ≠ id := by
        intro hc
        rw [hc] at h
        simp at h
      rw [resolve_tvar_skip x id ty rest hne]
      exact ih h.2

/-- a successful lookup witnesses key membership -/
theorem lookup_some_bound (s : Subst) (k : Int) (v : Tyx)
    (h : subst_lookup k s = some v) : bound_in k s = true := by
  induction s with
  | snil => nomatch h
  | scons sid sty stail ih =>
      simp only [subst_lookup] at h
      split at h
      · rename_i hd
        have hks : k = sid := (of_decide_eq_true hd).symm
        subst hks
        simp [bound_in]
      · simp only [bound_in]
        rw [ih h]
        simp

/-- lookup failure means the key is absent -/
theorem lookup_none_not_bound (s : Subst) (k : Int)
    (h : subst_lookup k s = none) : bound_in k s = false := by
  induction s with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [subst_lookup] at h
      split at h
      · nomatch h
      · simp only [bound_in, Bool.or_eq_false_iff]
        rename_i hd
        have hne : k ≠ sid := by
          intro hc
          rw [hc] at hd
          simp at hd
        exact ⟨by simp [hne], ih h⟩

/-- THE COMMUTATION KERNEL: resolution and renaming commute under
    apartness.  A1: renaming keys are not bound in σ (they never scan-hit);
    A2: renaming keys never occur in σ's range (scan outputs never mention
    them).  Both conditions are necessary — without A2 the leak case
    diverges. -/
theorem resolve_rename_commute (rs σ : Subst) (t : Tyx)
    (ha1 : ∀ k, bound_in k rs = true → bound_in k σ = false)
    (ha2 : ∀ k, bound_in k rs = true → subst_refs k σ = false) :
    resolve (rename_apply rs t) σ =
    rename_apply (map_vals (fun ty => resolve ty σ) rs) (resolve t σ) := by
  refine rename_apply.induct rs
    (motive_1 := fun ts => resolve_list (rename_apply_list rs ts) σ =
      rename_apply_list (map_vals (fun ty => resolve ty σ) rs) (resolve_list ts σ))
    (motive_2 := fun t => resolve (rename_apply rs t) σ =
      rename_apply (map_vals (fun ty => resolve ty σ) rs) (resolve t σ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x ov hlook
    have hkey : bound_in x rs = true := lookup_some_bound rs x ov hlook
    have hunb : bound_in x σ = false := ha1 x hkey
    have hself : resolve (Tyx.tvar x) σ = Tyx.tvar x := resolve_unbound_self x σ hunb
    simp only [rename_apply, hlook]
    rw [hself]
    simp only [rename_apply]
    have hml : subst_lookup x (map_vals (fun ty => resolve ty σ) rs) =
        some (resolve ov σ) := by
      rw [map_vals_lookup, hlook]
      rfl
    rw [hml]
  · intro x hlook
    simp only [rename_apply, hlook]
    symm
    apply rename_apply_no_keys
    intro v hv
    rw [map_vals_lookup]
    have hvars := vars_from (Tyx.tvar x) σ v hv
    cases hkv : bound_in v rs with
    | false =>
        rw [not_bound_lookup_none rs v hkv]
        rfl
    | true =>
        exfalso
        cases hvars with
        | inl hinput =>
            simp only [occurs_in] at hinput
            have hvx : v = x := of_decide_eq_true hinput
            have hnb := lookup_none_not_bound rs x hlook
            rw [← hvx] at hnb
            rw [hnb] at hkv
            simp at hkv
        | inr hrange =>
            have := ha2 v hkv
            rw [hrange] at this
            simp at this
  · intro e ih
    simp only [rename_apply, resolve]
    rw [ih]
  · intro es ih
    simp only [rename_apply, resolve]
    rw [ih]
  · intro args ret iha ihr
    simp only [rename_apply, resolve]
    rw [iha, ihr]
  · intro n xs ih
    simp only [rename_apply, resolve]
    rw [ih]
  · intro t2 hvar hlist htuple hfun hcon
    cases t2 with
    | tint => simp only [rename_apply, resolve]
    | tbool => simp only [rename_apply, resolve]
    | tstr => simp only [rename_apply, resolve]
    | tunit => simp only [rename_apply, resolve]
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)
  · simp only [rename_apply_list, resolve_list]
  · intro h2 t2 ih2 ih1
    simp only [rename_apply_list, resolve_list]
    rw [ih2, ih1]

/-- keys of a build_renaming substitution are members of the input
    scheme-variable list — the bridge from freshness to apartness -/
theorem build_renaming_keys (xs : List Int) (c k : Int) (rs : Subst) (rn : Int)
    (h : build_renaming xs c = Renaming.mk_renaming rs rn)
    (hk : bound_in k rs = true) :
    mem_int k xs = true := by
  induction xs generalizing c rs rn with
  | nil =>
      simp only [build_renaming] at h
      injection h with hrs hrn
      subst hrs
      exact Bool.noConfusion hk
  | cons h2 t2 ih =>
      simp only [build_renaming] at h
      cases hrec : build_renaming t2 (c + 1) with
      | mk_renaming rs2 rn2 =>
          rw [hrec] at h
          injection h with hrs hrn
          subst hrs
          simp only [bound_in, Bool.or_eq_true_iff] at hk
          simp only [mem_int, Bool.or_eq_true_iff]
          cases hk with
          | inl hkh =>
              left
              exact decide_eq_true (of_decide_eq_true hkh).symm
          | inr hkt =>
              right
              exact ih (c + 1) rs2 rn2 hrec hkt

/-- the assemble corollary: instantiation commutes with resolution.
    When the scheme variables are apart from σ (unbound in it and absent
    from its range), resolving the instantiated type equals resolving the
    scheme body first and then applying the resolved renaming — the
    connective tissue between the scheme layer and the unification layer. -/
theorem instantiate_resolve_commute (svars : List Int) (body : Tyx) (counter : Int)
    (itype : Tyx) (next : Int) (σ : Subst)
    (h : instantiate (Scheme.mk_scheme svars body) counter = Inst_result.mk_inst itype next)
    (ha1 : ∀ k, mem_int k svars = true → bound_in k σ = false)
    (ha2 : ∀ k, mem_int k svars = true → subst_refs k σ = false) :
    ∃ rs, build_renaming svars counter = Renaming.mk_renaming rs next ∧
      itype = rename_apply rs body ∧
      resolve itype σ =
        rename_apply (map_vals (fun ty => resolve ty σ) rs) (resolve body σ) := by
  cases hrec : build_renaming svars counter with
  | mk_renaming rs rn =>
      have hinst : instantiate (Scheme.mk_scheme svars body) counter =
          Inst_result.mk_inst (rename_apply rs body) rn := by
        simp only [instantiate, hrec]
      rw [hinst] at h
      cases h
      refine ⟨rs, rfl, rfl, ?_⟩
      apply resolve_rename_commute
      · intro k hk
        exact ha1 k (build_renaming_keys svars counter k rs next hrec hk)
      · intro k hk
        exact ha2 k (build_renaming_keys svars counter k rs next hrec hk)

/-! ### algorithm W soundness: the typing judgment

    The specification of type inference: the declarative typing rules
    of the simply-typed lambda calculus with let-polymorphism, as an
    inductive predicate. `InstOf` is the type-instance relation: a type
    is an instance of a scheme when it arises by substituting the
    quantified variables. -/

/-- type-instance relation: t is an instance of ⟨svars, body⟩ when some
    renaming of the quantified variables produces it -/
def InstOf (svars : List Int) (body : Tyx) (t : Tyx) : Prop :=
  ∃ rs : Subst, (∀ k, bound_in k rs = true → mem_int k svars = true) ∧
    rename_apply rs body = t

/-- the declarative typing judgment — the spec that algorithm W must
    satisfy. let-rule quantifies exactly as `generalize` does so the
    algorithm's generalization step matches the rule directly. -/
inductive HasType : Env → Expr → Tyx → Prop where
  | ty_int (e : Env) (n : Int) :
      HasType e (Expr.eint n) Tyx.tint
  | ty_var (e : Env) (x : Int) (svars : List Int) (body t : Tyx) :
      env_lookup x e = some (Scheme.mk_scheme svars body) →
      InstOf svars body t →
      HasType e (Expr.evar x) t
  | ty_lam (e : Env) (x : Int) (body : Expr) (a b : Tyx) :
      HasType (Env.econs x (Scheme.mk_scheme [] a) e) body b →
      HasType e (Expr.elam x body) (Tyx.tfun [a] b)
  | ty_app (e : Env) (f a : Expr) (ta tb : Tyx) :
      HasType e f (Tyx.tfun [ta] tb) →
      HasType e a ta →
      HasType e (Expr.eapp f a) tb
  | ty_let (e : Env) (x : Int) (v body : Expr) (tv tb : Tyx) (svars : List Int) :
      HasType e v tv →
      HasType (Env.econs x (Scheme.mk_scheme svars tv) e) body tb →
      HasType e (Expr.elet x v body) tb

/-- inference of an integer literal is immediately sound -/
theorem w_sound_int (e : Env) (n : Int) (s : Subst) (c : Int) (f : Fuel)
    (t : Tyx) (s' : Subst) (c' : Int)
    (h : w_infer e (Expr.eint n) s c f = some (Wresult.mk_wresult t s' c')) :
    HasType e (Expr.eint n) t := by
  simp only [w_infer] at h
  injection h with hw
  injection hw with ht hs hc
  subst ht
  exact HasType.ty_int e n

/-! ### the counter invariant: boundedness algebra

    Every type variable in play during inference is bounded by the
    threading counter. `below c t` means every variable of `t` is `< c`;
    `subst_below c s` bounds both keys and binding-type variables. The
    algebra here is the separation-style invariant that makes the
    apartness conditions of the commutation kernel hold in practice. -/

/-- all variables of a type are strictly below the counter -/
def below (c : Int) (t : Tyx) : Prop :=
  ∀ v, occurs_in v t = true → v < c

/-- list version -/
def below_list (c : Int) (ts : List Tyx) : Prop :=
  ∀ v, occurs_in_list v ts = true → v < c

/-- every key and every binding-type variable of the substitution is
    strictly below the counter -/
def subst_below (c : Int) : Subst → Prop
  | Subst.snil => True
  | Subst.scons sid sty stail => sid < c ∧ below c sty ∧ subst_below c stail

/-- list version of vars_from: resolution output variables come from the
    input list or the substitution's binding types -/
theorem vars_from_list (ts : List Tyx) (s : Subst) (v : Int) :
    occurs_in_list v (resolve_list ts s) = true →
    occurs_in_list v ts = true ∨ subst_refs v s = true := by
  induction ts with
  | nil =>
      intro hocc
      simp only [resolve_list, occurs_in_list] at hocc
      exact Bool.noConfusion hocc
  | cons h2 t2 ih =>
      intro hocc
      simp only [resolve_list, occurs_in_list, Bool.or_eq_true_iff] at hocc
      cases hocc with
      | inl hh =>
          cases vars_from h2 s v hh with
          | inl hl =>
              exact Or.inl (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inl hl)
          | inr hr => exact Or.inr hr
      | inr hh =>
          cases ih hh with
          | inl hl =>
              exact Or.inl (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inr hl)
          | inr hr => exact Or.inr hr

/-- the empty substitution is trivially bounded -/
theorem subst_below_nil (c : Int) : subst_below c Subst.snil := trivial

/-- occurs_in in a composite type decomposes — tlist case helper -/
theorem below_tlist (c : Int) (e : Tyx) (h : below c e) : below c (Tyx.tlist e) := by
  intro v hv
  simp only [occurs_in] at hv
  exact h v hv

theorem below_tcons (c : Int) (h2 : Tyx) (t2 : List Tyx)
    (hh : below c h2) (ht : below_list c t2) :
    below_list c (h2 :: t2) := by
  intro v hv
  simp only [occurs_in_list, Bool.or_eq_true_iff] at hv
  cases hv with
  | inl hl => exact hh v hl
  | inr hr => exact ht v hr

/-- a variable referenced in a bounded substitution's range is bounded -/
theorem subst_refs_below (v c : Int) (s : Subst)
    (hrange : subst_refs v s = true) (hs : subst_below c s) :
    v < c := by
  induction s with
  | snil => exact Bool.noConfusion hrange
  | scons sid sty stail ih =>
      simp only [subst_refs, Bool.or_eq_true_iff] at hrange
      simp only [subst_below] at hs
      cases hrange with
      | inl hty => exact hs.2.1 v hty
      | inr htail => exact ih htail hs.2.2

/-- resolution preserves boundedness: if the input and the substitution
    are below c, so is the output — scan outputs only draw variables
    from the input or the binding types (vars_from), both bounded -/
theorem below_resolve (c : Int) (t : Tyx) (s : Subst)
    (ht : below c t) (hs : subst_below c s) :
    below c (resolve t s) := by
  intro v hv
  have hvf := vars_from t s v hv
  cases hvf with
  | inl hin => exact ht v hin
  | inr hrange => exact subst_refs_below v c s hrange hs

/-- list version of resolution boundedness -/
theorem below_resolve_list (c : Int) (ts : List Tyx) (s : Subst)
    (ht : below_list c ts) (hs : subst_below c s) :
    below_list c (resolve_list ts s) := by
  intro v hv
  have hvf : occurs_in_list v ts = true ∨ subst_refs v s = true :=
    vars_from_list ts s v hv
  cases hvf with
  | inl hin => exact ht v hin
  | inr hrange => exact subst_refs_below v c s hrange hs

/-- bottom insertion preserves boundedness -/
theorem subst_below_insert (c x : Int) (ty : Tyx) (s : Subst)
    (hx : x < c) (hty : below c ty) (hs : subst_below c s) :
    subst_below c (insert_bottom x ty s) := by
  induction s with
  | snil =>
      simp only [insert_bottom, subst_below]
      exact ⟨hx, hty, trivial⟩
  | scons sid sty stail ih =>
      simp only [insert_bottom, subst_below] at *
      exact ⟨hs.1, hs.2.1, ih hs.2.2⟩

/-- a variable whose resolution output is a bounded tvar is itself
    bounded -/
theorem below_tvar_out (c : Int) (v : Int) (h : below c (Tyx.tvar v)) : v < c := by
  apply h
  simp [occurs_in]

/-- boundedness inversion helpers: a composite type is bounded iff its
    pieces are -/
theorem below_tlist_inv (c : Int) (e : Tyx) (h : below c (Tyx.tlist e)) : below c e := by
  intro v hv
  apply h
  simp only [occurs_in]
  exact hv

theorem below_cons_inv (c : Int) (h2 : Tyx) (t2 : List Tyx)
    (h : below_list c (h2 :: t2)) : below c h2 ∧ below_list c t2 := by
  constructor
  · intro v hv
    apply h
    simp only [occurs_in_list, Bool.or_eq_true_iff]
    exact Or.inl hv
  · intro v hv
    apply h
    simp only [occurs_in_list, Bool.or_eq_true_iff]
    exact Or.inr hv

theorem below_ttuple_inv (c : Int) (es : List Tyx) (h : below c (Tyx.ttuple es)) :
    below_list c es := by
  intro v hv
  apply h
  simp only [occurs_in]
  exact hv

theorem below_tcon_inv (c : Int) (n : String) (xs : List Tyx)
    (h : below c (Tyx.tcon n xs)) : below_list c xs := by
  intro v hv
  apply h
  simp only [occurs_in]
  exact hv

theorem below_tfun_inv (c : Int) (args : List Tyx) (ret : Tyx)
    (h : below c (Tyx.tfun args ret)) : below_list c args ∧ below c ret := by
  constructor
  · intro v hv
    apply h
    simp only [occurs_in, Bool.or_eq_true_iff]
    exact Or.inl hv
  · intro v hv
    apply h
    simp only [occurs_in, Bool.or_eq_true_iff]
    exact Or.inr hv

/-- unification preserves boundedness -/
theorem unify_below (f : Fuel) (c : Int) :
    (∀ a b s s', below c a → below c b → subst_below c s →
      unify a b s f = some s' → subst_below c s') ∧
    (∀ xs ys s s', below_list c xs → below_list c ys → subst_below c s →
      unify_pair_list xs ys s f = some s' → subst_below c s') := by
  induction f with
  | fz =>
      constructor
      · intro a b s s' ha hb hs h
        simp only [unify] at h
        nomatch h
      · intro xs ys s s' ha hb hs h
        simp only [unify_pair_list] at h
        nomatch h
  | fs fp ih =>
      obtain ⟨ihu, ihp⟩ := ih
      constructor
      · intro a b s s' ha hb hs h
        simp only [unify] at h
        split at h
        · rename_i heq
          injection h with hs'
          subst hs'
          exact hs
        · split at h
          · rename_i x bt hra
            split at h
            · nomatch h
            · rename_i hocc
              injection h with hs'
              subst hs'
              have hbres : below c (resolve b s) := below_resolve c b s hb hs
              have hbout : below c (resolve a s) := below_resolve c a s ha hs
              rw [hra] at hbout
              exact subst_below_insert c bt (resolve b s) s
                (below_tvar_out c bt hbout) hbres hs
          · rename_i hnotvar
            split at h
            · rename_i x bt hrb
              split at h
              · nomatch h
              · rename_i hocc
                injection h with hs'
                subst hs'
                have hares : below c (resolve a s) := below_resolve c a s ha hs
                have hbout : below c (resolve b s) := below_resolve c b s hb hs
                rw [hrb] at hbout
                exact subst_below_insert c bt (resolve a s) s
                  (below_tvar_out c bt hbout) hares hs
            · split at h
              · rename_i ea hra
                split at h
                · rename_i eb hrb
                  have harea : below c (resolve a s) := below_resolve c a s ha hs
                  have hbreb : below c (resolve b s) := below_resolve c b s hb hs
                  rw [hra] at harea
                  rw [hrb] at hbreb
                  exact ihu ea eb s s' (below_tlist_inv c ea harea) (below_tlist_inv c eb hbreb) hs h
                · nomatch h
              · rename_i xa hra
                split at h
                · rename_i xb hrb
                  have harea : below c (resolve a s) := below_resolve c a s ha hs
                  have hbreb : below c (resolve b s) := below_resolve c b s hb hs
                  rw [hra] at harea
                  rw [hrb] at hbreb
                  exact ihp xa xb s s' (below_ttuple_inv c xa harea) (below_ttuple_inv c xb hbreb) hs h
                · nomatch h
              · rename_i aa ra2 hra
                split at h
                · rename_i ab rb2 hrb
                  split at h
                  · rename_i ov hpair
                    have harea : below c (resolve a s) := below_resolve c a s ha hs
                    have hbreb : below c (resolve b s) := below_resolve c b s hb hs
                    rw [hra] at harea
                    rw [hrb] at hbreb
                    obtain ⟨haa, hra2⟩ := below_tfun_inv c aa ra2 harea
                    obtain ⟨hab, hrb2⟩ := below_tfun_inv c ab rb2 hbreb
                    have hov : subst_below c ov := ihp aa ab s ov haa hab hs hpair
                    have hb_ra2 : below c (resolve ra2 ov) := below_resolve c ra2 ov hra2 hov
                    have hb_rb2 : below c (resolve rb2 ov) := below_resolve c rb2 ov hrb2 hov
                    exact ihu ra2 rb2 ov s' hra2 hrb2 hov h
                  · nomatch h
                · nomatch h
              · rename_i na xa hra
                split at h
                · rename_i nb xb hrb
                  split at h
                  · rename_i hname
                    have harea : below c (resolve a s) := below_resolve c a s ha hs
                    have hbreb : below c (resolve b s) := below_resolve c b s hb hs
                    rw [hra] at harea
                    rw [hrb] at hbreb
                    exact ihp xa xb s s' (below_tcon_inv c na xa harea) (below_tcon_inv c nb xb hbreb) hs h
                  · nomatch h
                · nomatch h
              · nomatch h
      · intro xs ys s s' hxs hb hs h
        simp only [unify_pair_list] at h
        split at h
        · split at h
          · injection h with hs'
            subst hs'
            exact hs
          · nomatch h
        · split at h
          · nomatch h
          · split at h
            · rename_i ov hhead
              obtain ⟨hhx, htx⟩ := below_cons_inv c _ _ hxs
              obtain ⟨hhy, hty⟩ := below_cons_inv c _ _ hb
              exact ihp _ _ ov s' htx hty (ihu _ _ s ov hhx hhy hs hhead) h
            · nomatch h


/-- boundedness is monotone in the counter -/
theorem below_mono (c c' : Int) (t : Tyx) (h : below c t) (hle : c ≤ c') :
    below c' t := by
  intro v hv
  exact Int.lt_of_lt_of_le (h v hv) hle

theorem below_list_mono (c c' : Int) (ts : List Tyx) (h : below_list c ts) (hle : c ≤ c') :
    below_list c' ts := by
  intro v hv
  exact Int.lt_of_lt_of_le (h v hv) hle

theorem subst_below_mono (c c' : Int) (s : Subst) (h : subst_below c s) (hle : c ≤ c') :
    subst_below c' s := by
  induction s with
  | snil => trivial
  | scons sid sty stail ih =>
      simp only [subst_below] at *
      exact ⟨Int.lt_of_lt_of_le h.1 hle, below_mono c c' sty h.2.1 hle, ih h.2.2⟩

/-- every scheme body in the environment is bounded -/
def env_below (c : Int) : Env → Prop
  | Env.enil => True
  | Env.econs _ (Scheme.mk_scheme _ body) etail => below c body ∧ env_below c etail

/-- looked-up scheme bodies are bounded -/
theorem env_lookup_below (c : Int) (e : Env) (x : Int) (svars : List Int) (body : Tyx)
    (he : env_below c e)
    (h : env_lookup x e = some (Scheme.mk_scheme svars body)) :
    below c body := by
  induction e with
  | enil =>
      nomatch h
  | econs ex esch etail ih =>
      simp only [env_lookup] at h
      split at h
      · rename_i hd
        injection h with hsch
        cases esch with
        | mk_scheme sv b2 =>
            simp only [env_below] at he
            injection hsch with hsv hb
            subst hb
            exact he.1
      · rename_i hd
        cases esch with
        | mk_scheme sv b2 =>
            simp only [env_below] at he
            exact ih he.2 h


/-- build_renaming never decreases the counter -/
theorem build_renaming_counter_mono (xs : List Int) (c : Int) (rs : Subst) (rn : Int)
    (h : build_renaming xs c = Renaming.mk_renaming rs rn) :
    c ≤ rn := by
  induction xs generalizing c rs rn with
  | nil =>
      simp only [build_renaming] at h
      injection h with hrs hrn
      subst hrn
      exact Int.le_refl c
  | cons h2 t2 ih =>
      simp only [build_renaming] at h
      cases hrec : build_renaming t2 (c + 1) with
      | mk_renaming rs2 rn2 =>
          rw [hrec] at h
          cases h
          have hle : c + 1 ≤ rn2 := ih (c + 1) rs2 rn2 hrec
          exact (show c ≤ rn2 from by omega)

/-- instantiation never decreases the counter -/
theorem instantiate_counter_mono (svars : List Int) (body : Tyx) (counter next : Int)
    (itype : Tyx)
    (h : instantiate (Scheme.mk_scheme svars body) counter = Inst_result.mk_inst itype next) :
    counter ≤ next := by
  simp only [instantiate] at h
  cases hrec : build_renaming svars counter with
  | mk_renaming rs rn =>
      rw [hrec] at h
      injection h with hit hnext
      subst hnext
      exact build_renaming_counter_mono svars counter rs rn hrec

/-- instantiation output is bounded by the output counter: input body
    variables are below the input counter (hence below next), and fresh
    variables are below next by build_renaming_fresh — this is the
    boundedness half of instantiate_output_vars -/
theorem instantiate_below (svars : List Int) (body : Tyx) (counter next : Int)
    (itype : Tyx) (c : Int)
    (h : instantiate (Scheme.mk_scheme svars body) counter = Inst_result.mk_inst itype next)
    (hb : below counter body) :
    below next itype := by
  intro v hv
  have hout := instantiate_output_vars svars body counter next itype v h hv
  cases hout with
  | inl hin =>
      exact Int.lt_of_lt_of_le (hb v hin) (instantiate_counter_mono svars body counter next itype h)
  | inr hfresh => exact hfresh.2

/-- a type with no occurrences of any variable is trivially bounded -/
theorem below_of_no_occurs (c : Int) (t : Tyx)
    (h : ∀ v, occurs_in v t = false) : below c t := by
  intro v hv
  rw [h v] at hv
  simp at hv

/-- tint has no variables -/
theorem below_tint (c : Int) : below c Tyx.tint :=
  below_of_no_occurs c Tyx.tint (fun v => by simp [occurs_in])

/-- environment boundedness is monotone -/
theorem env_below_mono (c c' : Int) (e : Env) (h : env_below c e) (hle : c ≤ c') :
    env_below c' e := by
  induction e with
  | enil => trivial
  | econs ex esch etail ih =>
      cases esch with
      | mk_scheme sv b2 =>
          simp only [env_below] at *
          exact ⟨below_mono c c' b2 h.1 hle, ih h.2⟩

/-- extending the environment with a bounded scheme preserves boundedness -/
theorem env_below_cons (c : Int) (x : Int) (body : Tyx) (e : Env)
    (hb : below c body) (he : env_below c e) :
    env_below c (Env.econs x (Scheme.mk_scheme [] body) e) := by
  simp only [env_below]
  exact ⟨hb, he⟩

/-- resolving the environment preserves boundedness -/
theorem env_resolve_below (c : Int) (e : Env) (s : Subst)
    (he : env_below c e) (hs : subst_below c s) :
    env_below c (env_resolve e s) := by
  induction e with
  | enil => trivial
  | econs ex esch etail ih =>
      cases esch with
      | mk_scheme sv b2 =>
          simp only [env_below] at *
          simp only [env_resolve]
          constructor
          · exact below_resolve c b2 s he.1 hs
          · exact ih he.2


theorem w_infer_below (e : Env) (ex : Expr) (s : Subst) (c : Int) (f : Fuel)
    (t : Tyx) (s' : Subst) (c' : Int)
    (he : env_below c e) (hs : subst_below c s)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c')) :
    c ≤ c' ∧ below c' t ∧ subst_below c' s' := by
  induction ex generalizing e s c f t s' c' with
  | eint n =>
      simp only [w_infer] at h
      injection h with hw
      injection hw with ht hs2 hc2
      subst ht
      subst hs2
      subst hc2
      exact ⟨Int.le_refl c, below_tint c, hs⟩
  | evar x =>
      simp only [w_infer] at h
      split at h
      · rename_i sch hlook
        cases sch with
        | mk_scheme svars body =>
            cases hinst : instantiate (Scheme.mk_scheme svars body) c with
            | mk_inst itype next =>
                rw [hinst] at h
                simp only [] at h
                injection h with hw
                injection hw with ht hs2 hc2
                subst hs2
                subst hc2
                have hb : below c body := env_lookup_below c e x svars body he hlook
                subst ht
                refine ⟨?_, ?_, ?_⟩
                · exact instantiate_counter_mono svars body c next itype hinst
                · exact instantiate_below svars body c next itype c hinst hb
                · exact subst_below_mono c next s hs
                    (instantiate_counter_mono svars body c next itype hinst)
      · nomatch h
  | elam x body ih =>
      simp only [w_infer] at h
      split at h
      · rename_i wr hrec
        cases wr with
        | mk_wresult wt ws wc =>
            simp only [] at h
            injection h with hw
            injection hw with ht hs2 hc2
            subst hs2
            subst hc2
            have hfresh : below (c + 1) (Tyx.tvar c) := by
              intro v hv
              simp only [occurs_in] at hv
              have hvc : v = c := of_decide_eq_true hv
              subst hvc
              omega
            have he' : env_below (c + 1) (Env.econs x (mono_scheme (Tyx.tvar c)) e) :=
              env_below_cons (c + 1) x (Tyx.tvar c) e hfresh
                (env_below_mono c (c + 1) e he (by omega))
            have hs' : subst_below (c + 1) s := subst_below_mono c (c + 1) s hs (by omega)
            obtain ⟨hle, hwt, hws⟩ := ih _ _ _ _ _ _ _ he' hs' hrec
            refine ⟨by omega, ?_, hws⟩
            subst ht
            intro v hv
            simp only [occurs_in, Bool.or_eq_true_iff] at hv
            cases hv with
            | inl hl =>
                simp only [occurs_in_list, Bool.or_eq_true_iff] at hl
                cases hl with
                | inl hl2 =>
                    have hb1 : below wc (Tyx.tvar c) := by
                      intro v2 hv2
                      simp only [occurs_in] at hv2
                      have : v2 = c := of_decide_eq_true hv2
                      subst this
                      omega
                    exact below_resolve wc (Tyx.tvar c) ws hb1 hws v hl2
                | inr hr2 => exact Bool.noConfusion hr2
            | inr hr => exact hwt v hr
      · nomatch h
  | eapp ef ea ihf iha =>
      simp only [w_infer] at h
      split at h
      · rename_i wrf hrecf
        cases wrf with
        | mk_wresult wtf wsf wcf =>
            simp only [] at h
            split at h
            · rename_i wra hreca
              cases wra with
              | mk_wresult wta wsa wca =>
                  simp only [] at h
                  split at h
                  · rename_i fs hu
                    injection h with hw
                    injection hw with ht hs2 hc2
                    subst ht
                    subst hs2
                    subst hc2
                    obtain ⟨hlef, hwtf, hwsf⟩ := ihf _ _ _ _ _ _ _ he hs hrecf
                    have he2 : env_below wcf e := env_below_mono c wcf e he hlef
                    obtain ⟨hlea, hwta, hwsa⟩ := iha _ _ _ _ _ _ _ he2 hwsf hreca
                    have hwtf2 : below (wca + 1) wtf :=
                      below_mono wcf (wca + 1) wtf hwtf (by omega)
                    have htarget : below (wca + 1) (Tyx.tfun [wta] (Tyx.tvar wca)) := by
                      intro v hv
                      simp only [occurs_in, Bool.or_eq_true_iff] at hv
                      cases hv with
                      | inl hl =>
                          simp only [occurs_in_list, Bool.or_eq_true_iff] at hl
                          cases hl with
                          | inl hl2 => exact Int.lt_trans (hwta v hl2) (by omega)
                          | inr hr2 => exact Bool.noConfusion hr2
                      | inr hr =>
                          have : v = wca := of_decide_eq_true hr
                          subst this
                          omega
                    have hwsa2 : subst_below (wca + 1) wsa :=
                      subst_below_mono wca (wca + 1) wsa hwsa (by omega)
                    have hfs : subst_below (wca + 1) fs :=
                      (unify_below f (wca + 1)).1 wtf _ wsa fs hwtf2 htarget hwsa2 hu
                    refine ⟨by omega, ?_, hfs⟩
                    intro v hv
                    simp only [occurs_in] at hv
                    have : v = wca := of_decide_eq_true hv
                    subst this
                    omega
                  · nomatch h
            · nomatch h
      · nomatch h
  | elet x bound bbody ihb ihb2 =>
      simp only [w_infer] at h
      split at h
      · rename_i wrv hrecb
        cases wrv with
        | mk_wresult wtv wsv wcv =>
            simp only [] at h
            obtain ⟨hleb, hwtv, hwsv⟩ := ihb _ _ _ _ _ _ _ he hs hrecb
            have hbgen : below wcv (resolve wtv wsv) := below_resolve wcv wtv wsv hwtv hwsv
            have he' : env_below wcv (Env.econs x
                (generalize (env_free_vars (env_resolve e wsv)) (resolve wtv wsv)) e) := by
              simp only [generalize, env_below]
              exact ⟨hbgen, env_below_mono c wcv e he hleb⟩
            have hih2 := ihb2 _ _ wcv _ _ _ _ he' hwsv h
            exact ⟨Int.le_trans hleb hih2.1, hih2.2.1, hih2.2.2⟩
      · nomatch h


/-! ### substitution invariance of typing

    the mega-lemma: typing is closed under substitution.  the var case
    is exactly the commutation kernel — the instance witness composes
    with the substitution.  the apartness needed (scheme variables avoid
    the substitution) is carried as an explicit environment hypothesis;
    in the algorithm-W application it is the protected-variable invariant
    that the counter discipline maintains. -/

/-- a variable strictly below c cannot be a key of a below-c
    substitution; a variable at or above c cannot be referenced either —
    the numeric separation that derives apartness from boundedness -/
theorem not_bound_of_below (c k : Int) (σ : Subst)
    (hs : subst_below c σ) (hk : c ≤ k) :
    bound_in k σ = false := by
  induction σ with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [subst_below] at hs
      simp only [bound_in, Bool.or_eq_false_iff]
      constructor
      · have : k ≠ sid := by omega
        simp [this]
      · exact ih hs.2.2

theorem not_refs_of_below (c k : Int) (σ : Subst)
    (hs : subst_below c σ) (hk : c ≤ k) :
    subst_refs k σ = false := by
  induction σ with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [subst_below] at hs
      simp only [subst_refs, Bool.or_eq_false_iff]
      constructor
      · cases hocc : occurs_in k sty with
        | false => rfl
        | true =>
            exfalso
            have := hs.2.1 k hocc
            omega
      · exact ih hs.2.2


/-- lookup commutes with env_resolve: the resolved environment has the
    same keys, with scheme bodies resolved -/
theorem env_lookup_resolve (x : Int) (e : Env) (σ : Subst) (svars : List Int) (body : Tyx)
    (h : env_lookup x e = some (Scheme.mk_scheme svars body)) :
    env_lookup x (env_resolve e σ) = some (Scheme.mk_scheme svars (resolve body σ)) := by
  induction e with
  | enil => nomatch h
  | econs ex esch etail ih =>
      simp only [env_lookup] at h
      split at h
      · rename_i hd
        injection h with hsch
        subst hsch
        simp only [env_resolve, env_lookup]
        split
        · rfl
        · rename_i hd2
          exfalso
          exact hd2 hd
      · rename_i hd
        cases esch with
        | mk_scheme sv2 b2 =>
            have h2 := ih h
            simp only [env_resolve, env_lookup]
            split
            · rename_i hd3
              exfalso
              exact hd hd3
            · exact h2

/-- map_vals preserves keys: the key membership is unchanged -/
theorem map_vals_bound (f : Tyx → Tyx) (rs : Subst) (k : Int) :
    bound_in k (map_vals f rs) = bound_in k rs := by
  induction rs with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [map_vals, bound_in, ih]


/-- expression contains no let — the lambda fragment.  derivations of
    let-free expressions cannot use the let rule, making substitution
    invariance fully provable for the fragment -/
def no_elet : Expr → Bool
  | Expr.eint _ => true
  | Expr.evar _ => true
  | Expr.elam _ body => no_elet body
  | Expr.eapp f a => no_elet f && no_elet a
  | Expr.elet _ _ _ => false

/-- the let rule never appears in a let-free derivation: the conclusion
    expression shape contradicts the fragment hypothesis -/
theorem no_elet_lam_body (x : Int) (body : Expr) :
    no_elet (Expr.elam x body) = true → no_elet body = true := by
  simp only [no_elet]; intro h; exact h

theorem no_elet_app_left (f a : Expr) :
    no_elet (Expr.eapp f a) = true → no_elet f = true := by
  simp only [no_elet]
  intro h
  exact Bool.and_eq_true_iff.mp h |>.1

theorem no_elet_app_right (f a : Expr) :
    no_elet (Expr.eapp f a) = true → no_elet a = true := by
  simp only [no_elet]
  intro h
  exact Bool.and_eq_true_iff.mp h |>.2

/-- SUBSTITUTION INVARIANCE (apartness form): typing is closed under
    triangular substitution whenever every quantified variable of every
    environment scheme is apart from the substitution — never bound in
    it and never referenced in its range.  the var case is exactly the
    commutation kernel. -/
theorem has_type_subst (σ : Subst) :
    ∀ {e : Env} {ex : Expr} {t : Tyx}, HasType e ex t → no_elet ex = true → triangular σ →
    (∀ x svars body, env_lookup x e = some (Scheme.mk_scheme svars body) →
      ∀ k, mem_int k svars = true → bound_in k σ = false ∧ subst_refs k σ = false) →
    HasType (env_resolve e σ) ex (resolve t σ) := by
  intro e ex t ht
  induction ht with
  | ty_int e2 n =>
      intro hnl htri hapart
      simp only [resolve]
      exact HasType.ty_int _ _
  | ty_var e2 x svars body t2 hlook hinst =>
      intro hnl htri hapart
      obtain ⟨rs, hkeys, hren⟩ := hinst
      have hlook2 := env_lookup_resolve x e2 σ svars body hlook
      have hrw : resolve t2 σ = rename_apply (map_vals (fun ty => resolve ty σ) rs) (resolve body σ) := by
        rw [← hren]
        exact resolve_rename_commute rs σ body
          (fun k hk => (hapart x svars body hlook k (hkeys k hk)).1)
          (fun k hk => (hapart x svars body hlook k (hkeys k hk)).2)
      rw [hrw]
      apply HasType.ty_var _ _ svars (resolve body σ) _ hlook2
      exact ⟨map_vals (fun ty => resolve ty σ) rs,
        (fun k hk => hkeys k (by rw [map_vals_bound] at hk; exact hk)), rfl⟩
  | ty_lam e2 x body a b hh ih =>
      intro hnl htri hapart
      simp only [resolve, resolve_list]
      apply HasType.ty_lam
      apply ih (no_elet_lam_body x body hnl) htri
      intro x2 svars body2 hlook2 k hk
      simp only [env_lookup] at hlook2
      split at hlook2
      · rename_i hd
        injection hlook2 with hsch
        injection hsch with hsv hb2
        subst hsv
        exact Bool.noConfusion hk
      · exact hapart x2 svars body2 hlook2 k hk
  | ty_app e2 f2 a2 ta tb hf2 ha2 ihf iha =>
      intro hnl htri hapart
      have hfun : resolve (Tyx.tfun [ta] tb) σ = Tyx.tfun [resolve ta σ] (resolve tb σ) := by
        simp only [resolve, resolve_list]
      have h1 := ihf (no_elet_app_left f2 a2 hnl) htri hapart
      rw [hfun] at h1
      exact HasType.ty_app _ _ _ (resolve ta σ) (resolve tb σ)
        h1 (iha (no_elet_app_right f2 a2 hnl) htri hapart)
  | ty_let e2 x v body tv tb svars hv2 hb2 ihv ihb =>
      intro hnl htri hapart
      exact Bool.noConfusion hnl


/-! ### the main soundness theorem for the lambda fragment

    monomorphic environments: every scheme quantifies nothing, so the
    apartness conditions are vacuous throughout — the assembly never
    needs the protected-variable invariant.  polymorphic instantiation
    correctness is independently established by instantiate_output_vars
    and instantiate_resolve_commute. -/

/-- every scheme in the environment is monomorphic -/
def env_mono : Env → Prop
  | Env.enil => True
  | Env.econs _ (Scheme.mk_scheme svars _) etail => svars = [] ∧ env_mono etail

/-- mono lookup: looked-up schemes quantify nothing -/
theorem env_mono_lookup (e : Env) (x : Int) (svars : List Int) (body : Tyx)
    (hm : env_mono e)
    (h : env_lookup x e = some (Scheme.mk_scheme svars body)) :
    svars = [] := by
  induction e with
  | enil => nomatch h
  | econs ex esch etail ih =>
      cases esch with
      | mk_scheme sv2 b2 =>
          simp only [env_mono] at hm
          simp only [env_lookup] at h
          split at h
          · injection h with hsch
            injection hsch with hsv hb
            subst hsv
            exact hm.1
          · exact ih hm.2 h

/-- apartness is vacuous for monomorphic environments -/
theorem mono_apart (e : Env) (hm : env_mono e) (σ : Subst) :
    ∀ x svars body, env_lookup x e = some (Scheme.mk_scheme svars body) →
      ∀ k, mem_int k svars = true → bound_in k σ = false ∧ subst_refs k σ = false := by
  intro x svars body hlook k hk
  have hmono := env_mono_lookup e x svars body hm hlook
  subst hmono
  simp [mem_int] at hk

/-- mono extension preserves monomorphicity -/
theorem env_mono_cons (x : Int) (a : Tyx) (e : Env) (hm : env_mono e) :
    env_mono (Env.econs x (Scheme.mk_scheme [] a) e) :=
  ⟨rfl, hm⟩

/-- instantiating a monomorphic scheme is the identity on the body -/
theorem instantiate_mono_body (body : Tyx) (counter : Int) :
    instantiate (Scheme.mk_scheme [] body) counter =
      Inst_result.mk_inst body counter := by
  simp only [instantiate, build_renaming]
  rw [rename_apply_sn]/- UnifyProofs.lean — soundness layer for the pure unification model.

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

/-- subst_refs decomposes over bottom insertion: the appended binding type
    contributes its variables -/
theorem subst_refs_insert (v id : Int) (ty : Tyx) (s : Subst) :
    subst_refs v (insert_bottom id ty s) = (subst_refs v s || occurs_in v ty) := by
  induction s with
  | snil => simp only [insert_bottom, subst_refs, Bool.false_or, Bool.or_false]
  | scons x xty stail ih =>
      simp only [insert_bottom, subst_refs, ih]
      rw [Bool.or_assoc]

/-- triangularity is preserved by bottom-insertion of a fully-resolved
    binding whose variables are unbound and which passes the occurs check -/
theorem triangular_insert (s : Subst) (id : Int) (ty : Tyx)
    (htri : triangular s)
    (hunbound : ∀ v, occurs_in v ty = true → bound_in v s = false)
    (hself : occurs_in id ty = false) :
    triangular (insert_bottom id ty s) := by
  induction s with
  | snil =>
      simp only [insert_bottom, triangular]
      refine ⟨trivial, rfl, ?_⟩
      intro v hv hvid
      subst hvid
      rw [hv] at hself
      simp at hself
  | scons x xty stail ih =>
      obtain ⟨htri_tail, hrefs, hselfx⟩ := htri
      simp only [insert_bottom, triangular]
      have htail : triangular (insert_bottom id ty stail) := ih htri_tail (by
        intro v hv
        have hb := hunbound v hv
        simp only [bound_in, Bool.or_eq_false_iff] at hb
        exact hb.2)
      refine ⟨htail, ?_, ?_⟩
      · rw [subst_refs_insert, hrefs, Bool.false_or]
        cases hocc : occurs_in x ty with
        | false => rfl
        | true =>
            have hb := hunbound x hocc
            simp only [bound_in, Bool.or_eq_false_iff] at hb
            simp at hb
      · exact hselfx

/-- list version of the re-resolution identity -/
theorem reresolve_list (ts : List Tyx) (s s' : Subst) (hext : Extends s' s) :
    triangular s → resolve_list ts s' = resolve_list (resolve_list ts s) s' := by
  induction ts with
  | nil => intro; simp only [resolve_list]
  | cons hd tl ih =>
      intro htri
      simp only [resolve_list]
      rw [reresolve hd s s' hext htri, ih htri]

/-- unification preserves triangularity: bindings are inserted only for
    variables whose resolution passed the occurs check, and the inserted
    type is fully resolved so its variables are globally unbound. -/
theorem unify_triangular (f : Fuel) :
    (∀ a b s s', triangular s → unify a b s f = some s' → triangular s') ∧
    (∀ xs ys s s', triangular s → unify_pair_list xs ys s f = some s' → triangular s') := by
  induction f with
  | fz =>
      constructor
      · intro a b s s' htri h
        simp only [unify] at h
        nomatch h
      · intro xs ys s s' htri h
        simp only [unify_pair_list] at h
        nomatch h
  | fs fp ih =>
      obtain ⟨ihu, ihp⟩ := ih
      constructor
      · intro a b s s' htri h
        simp only [unify] at h
        split at h
        · injection h with hs
          subst hs
          exact htri
        · split at h
          · rename_i x bt hra
            split at h
            · nomatch h
            · rename_i hocc
              injection h with hs
              subst hs
              exact triangular_insert s bt (resolve b s) htri
                (fun v hv => output_vars_unbound b s htri v hv)
                (Bool.not_eq_true _ ▸ hocc)
          · rename_i hnotvar
            split at h
            · rename_i x bt hrb
              split at h
              · nomatch h
              · rename_i hocc
                injection h with hs
                subst hs
                exact triangular_insert s bt (resolve a s) htri
                  (fun v hv => output_vars_unbound a s htri v hv)
                  (Bool.not_eq_true _ ▸ hocc)
            · split at h
              · split at h
                · exact ihu _ _ _ _ htri h
                · nomatch h
              · split at h
                · exact ihp _ _ _ _ htri h
                · nomatch h
              · split at h
                · split at h
                  · rename_i ov hpair
                    rename_i aa ra2 ab rb2 hra2 hrb2
                    exact ihu _ _ _ _ (ihp _ _ _ _ htri hpair) h
                  · nomatch h
                · nomatch h
              · split at h
                · split at h
                  · exact ihp _ _ _ _ htri h
                  · nomatch h
                · nomatch h
              · nomatch h
      · intro xs ys s s' htri h
        simp only [unify_pair_list] at h
        split at h
        · split at h
          · injection h with hs
            subst hs
            exact htri
          · nomatch h
        · split at h
          · nomatch h
          · split at h
            · rename_i ov hhead
              exact ihp _ _ _ _ (ihu _ _ _ _ htri hhead) h
            · nomatch h

/-- the main soundness theorem: whenever fuelled unification succeeds on a
    triangular substitution, both input types resolve to the same type under
    the extended substitution. Proven simultaneously with the pair-list
    version by induction on fuel. -/
theorem unify_sound (f : Fuel) :
    (∀ a b s s', triangular s → unify a b s f = some s' → resolve a s' = resolve b s') ∧
    (∀ xs ys s s', triangular s → unify_pair_list xs ys s f = some s' →
      resolve_list xs s' = resolve_list ys s') := by
  induction f with
  | fz =>
      constructor
      · intro a b s s' htri h
        simp only [unify] at h
        nomatch h
      · intro xs ys s s' htri h
        simp only [unify_pair_list] at h
        nomatch h
  | fs fp ih =>
      obtain ⟨ihu, ihp⟩ := ih
      constructor
      · intro a b s s' htri h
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
            · split at h
              · rename_i ea hra
                split at h
                · rename_i eb hrb
                  have hext : Extends s' s := (unify_extends fp).1 ea eb s s' h
                  have hr1 : resolve a s' = Tyx.tlist (resolve ea s') := by
                    rw [reresolve a s s' hext htri, hra]
                    simp only [resolve]
                  have hr2 : resolve b s' = Tyx.tlist (resolve eb s') := by
                    rw [reresolve b s s' hext htri, hrb]
                    simp only [resolve]
                  rw [hr1, hr2, ihu ea eb s s' htri h]
                · nomatch h
              · rename_i xa hra
                split at h
                · rename_i xb hrb
                  have hext : Extends s' s := (unify_extends fp).2 xa xb s s' h
                  have hr1 : resolve a s' = Tyx.ttuple (resolve_list xa s') := by
                    rw [reresolve a s s' hext htri, hra]
                    simp only [resolve]
                  have hr2 : resolve b s' = Tyx.ttuple (resolve_list xb s') := by
                    rw [reresolve b s s' hext htri, hrb]
                    simp only [resolve]
                  rw [hr1, hr2, ihp xa xb s s' htri h]
                · nomatch h
              · rename_i aa ra2 hra
                split at h
                · rename_i ab rb2 hrb
                  split at h
                  · rename_i ov hpair
                    have htri_ov : triangular ov := (unify_triangular fp).2 aa ab s ov htri hpair
                    have hext_ov : Extends ov s := (unify_extends fp).2 aa ab s ov hpair
                    have hext_s'ov : Extends s' ov := (unify_extends fp).1 ra2 rb2 ov s' h
                    have hext : Extends s' s := extends_trans hext_s'ov hext_ov
                    have hr1 : resolve a s' = Tyx.tfun (resolve_list aa s') (resolve ra2 s') := by
                      rw [reresolve a s s' hext htri, hra]
                      simp only [resolve]
                    have hr2 : resolve b s' = Tyx.tfun (resolve_list ab s') (resolve rb2 s') := by
                      rw [reresolve b s s' hext htri, hrb]
                      simp only [resolve]
                    have hret : resolve ra2 s' = resolve rb2 s' := ihu ra2 rb2 ov s' htri_ov h
                    have hargs2 : resolve_list aa ov = resolve_list ab ov := ihp aa ab s ov htri hpair
                    have hargs : resolve_list aa s' = resolve_list ab s' :=
                      extends_preserve_list aa ab ov s' hext_s'ov hargs2
                    rw [hr1, hr2, hargs, hret]
                  · nomatch h
                · nomatch h
              · rename_i na xa hra
                split at h
                · rename_i nb xb hrb
                  split at h
                  · have hext : Extends s' s := (unify_extends fp).2 xa xb s s' h
                    have hr1 : resolve a s' = Tyx.tcon na (resolve_list xa s') := by
                      rw [reresolve a s s' hext htri, hra]
                      simp only [resolve]
                    have hr2 : resolve b s' = Tyx.tcon nb (resolve_list xb s') := by
                      rw [reresolve b s s' hext htri, hrb]
                      simp only [resolve]
                    rename_i hname
                    have hn : na = nb := of_decide_eq_true hname
                    rw [hr1, hr2, hn, ihp xa xb s s' htri h]
                  · nomatch h
                · nomatch h
              · nomatch h
      · intro xs ys s s' htri h
        simp only [unify_pair_list] at h
        split at h
        · split at h
          · injection h with hs
            subst hs
            rfl
          · nomatch h
        · split at h
          · nomatch h
          · split at h
            · rename_i ov hhead
              have htri_ov : triangular ov := (unify_triangular fp).1 _ _ s ov htri hhead
              have hext_s'ov : Extends s' ov := (unify_extends fp).2 _ _ ov s' h
              have hhead2 : resolve _ ov = resolve _ ov := ihu _ _ s ov htri hhead
              have hheadlift := extends_preserve _ _ ov s' hext_s'ov hhead2
              have htail : resolve_list _ s' = resolve_list _ s' := ihp _ _ ov s' htri_ov h
              simp only [resolve_list]
              rw [hheadlift, htail]
            · nomatch h

/- ---------- scheme layer proofs ---------- -/

/-- instantiation with empty quantified variables is the identity:
    structural single-pass renaming with an empty substitution -/
theorem rename_apply_sn (t : Tyx) : rename_apply Subst.snil t = t := by
  refine rename_apply.induct Subst.snil
    (motive_1 := fun ts => rename_apply_list Subst.snil ts = ts)
    (motive_2 := fun t => rename_apply Subst.snil t = t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x ov hlook
    simp only [subst_lookup] at hlook
    nomatch hlook
  · intro x hlook
    simp only [rename_apply, hlook]
  · intro e ih
    simp only [rename_apply, ih]
  · intro es ih
    simp only [rename_apply, ih]
  · intro args ret iha ihr
    simp only [rename_apply, iha, ihr]
  · intro n xs ih
    simp only [rename_apply, ih]
  · intro t2 hvar hlist htuple hfun hcon
    cases t2 with
    | tint => rfl
    | tbool => rfl
    | tstr => rfl
    | tunit => rfl
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)
  · rfl
  · intro h2 t2 ih2 ih1
    simp only [rename_apply_list, ih2, ih1]

theorem instantiate_mono (body : Tyx) (counter : Int) :
    instantiate (Scheme.mk_scheme [] body) counter = Inst_result.mk_inst body counter := by
  simp only [instantiate, build_renaming]
  rw [rename_apply_sn]

/-- counter arithmetic: the final counter advances by exactly the number
    of quantified variables -/
theorem build_renaming_next (xs : List Int) (c : Int) (rs : Subst) (rn : Int)
    (h : build_renaming xs c = Renaming.mk_renaming rs rn) :
    rn = c + xs.length := by
  induction xs generalizing c rs rn with
  | nil =>
      simp only [build_renaming] at h
      injection h with h1 h2
      subst h2
      simp
  | cons hd tl ih =>
      cases hrec : build_renaming tl (c + 1) with
      | mk_renaming rs2 rn2 =>
          have hih := ih (c + 1) rs2 rn2 hrec
          simp only [build_renaming, hrec] at h
          injection h with h1 h2
          subst h2
          rw [hih]
          simp [List.length]
          omega

/-- positional correctness: the head variable maps to the counter value -/
theorem build_renaming_lookup_head (hd : Int) (tl : List Int) (c : Int) (rs : Subst) (rn : Int)
    (h : build_renaming (hd :: tl) c = Renaming.mk_renaming rs rn) :
    subst_lookup hd rs = some (Tyx.tvar c) := by
  cases hrec : build_renaming tl (c + 1) with
  | mk_renaming rs2 rn2 =>
      simp only [build_renaming, hrec] at h
      injection h with h1 h2
      subst h1
      simp only [subst_lookup]
      simp

/-- freshness: every fresh id ASSIGNED by the renaming lies in
    [counter, next) — variables introduced by instantiation cannot collide
    with anything below the start counter. The keys (quantified var ids)
    are irrelevant; it is the values that are fresh. -/
theorem build_renaming_fresh (xs : List Int) (c : Int) (rs : Subst) (rn : Int) (k v : Int)
    (h : build_renaming xs c = Renaming.mk_renaming rs rn)
    (hlook : subst_lookup k rs = some (Tyx.tvar v)) :
    c ≤ v ∧ v < rn := by
  induction xs generalizing c rs rn with
  | nil =>
      simp only [build_renaming] at h
      injection h with h1 h2
      subst h1
      simp only [subst_lookup] at hlook
      nomatch hlook
  | cons hd tl ih =>
      cases hrec : build_renaming tl (c + 1) with
      | mk_renaming rs2 rn2 =>
          simp only [build_renaming, hrec] at h
          injection h with h1 h2
          subst h1
          subst h2
          have hnext := build_renaming_next tl (c + 1) rs2 rn2 hrec
          simp only [subst_lookup] at hlook
          split at hlook
          · rename_i hdec
            injection hlook with hv
            injection hv with hvv
            subst hvv
            constructor
            · exact Int.le_refl c
            · rw [hnext]
              omega
          · rename_i hdec
            obtain ⟨ihl, ihr⟩ := ih (c + 1) rs2 rn2 hrec hlook
            omega


/-- a lookup hit means the binding type sits inside the substitution, so
    its variables count as substitution references -/
theorem subst_lookup_refs (s : Subst) (k : Int) (t : Tyx) (v : Int)
    (hlook : subst_lookup k s = some t) (hocc : occurs_in v t = true) :
    subst_refs v s = true := by
  induction s with
  | snil =>
      simp only [subst_lookup] at hlook
      nomatch hlook
  | scons sid sty stail ih =>
      simp only [subst_lookup] at hlook
      simp only [subst_refs, Bool.or_eq_true_iff]
      split at hlook
      · injection hlook with hh
        subst hh
        exact Or.inl hocc
      · exact Or.inr (ih hlook)

/-- variables in a structurally renamed type come from the input type or
    from the renaming substitution's binding types — the rename-apply
    analogue of vars_from, much simpler because application is single-pass -/
theorem rename_vars_from (t : Tyx) (s : Subst) (v : Int) :
    occurs_in v (rename_apply s t) = true →
    occurs_in v t = true ∨ subst_refs v s = true := by
  refine rename_apply.induct s
    (motive_1 := fun ts => occurs_in_list v (rename_apply_list s ts) = true →
      occurs_in_list v ts = true ∨ subst_refs v s = true)
    (motive_2 := fun t => occurs_in v (rename_apply s t) = true →
      occurs_in v t = true ∨ subst_refs v s = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x ov hlook hocc
    simp only [rename_apply, hlook] at hocc
    exact Or.inr (subst_lookup_refs s x ov v hlook hocc)
  · intro x hlook hocc
    simp only [rename_apply, hlook] at hocc
    exact Or.inl hocc
  · intro e ih hocc
    simp only [rename_apply] at hocc
    have := ih hocc
    cases this with
    | inl hl => exact Or.inl hl
    | inr hr => exact Or.inr hr
  · intro es ih hocc
    simp only [rename_apply] at hocc
    have := ih hocc
    cases this with
    | inl hl => exact Or.inl hl
    | inr hr => exact Or.inr hr
  · intro args ret iha ihr hocc
    simp only [rename_apply, occurs_in, Bool.or_eq_true_iff] at hocc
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
  · intro n xs ih hocc
    simp only [rename_apply] at hocc
    have := ih hocc
    cases this with
    | inl hl => exact Or.inl hl
    | inr hr => exact Or.inr hr
  · intro t2 hvar hlist htuple hfun hcon hocc
    cases t2 with
    | tint => simp only [rename_apply, occurs_in] at hocc; nomatch hocc
    | tbool => simp only [rename_apply, occurs_in] at hocc; nomatch hocc
    | tstr => simp only [rename_apply, occurs_in] at hocc; nomatch hocc
    | tunit => simp only [rename_apply, occurs_in] at hocc; nomatch hocc
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)
  · intro hocc
    simp only [rename_apply_list] at hocc
    nomatch hocc
  · intro h2 t2 ih2 ih1 hocc
    simp only [rename_apply_list, occurs_in_list, Bool.or_eq_true_iff] at hocc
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

/-- any variable referenced by a build-renaming substitution is one of the
    fresh ids it assigned — binding types are exactly the fresh tvars -/
theorem renaming_refs_fresh (xs : List Int) (c : Int) (rs : Subst) (rn : Int) (v : Int)
    (h : build_renaming xs c = Renaming.mk_renaming rs rn)
    (hrefs : subst_refs v rs = true) :
    c ≤ v ∧ v < rn := by
  induction xs generalizing c rs rn with
  | nil =>
      simp only [build_renaming] at h
      injection h with h1 h2
      subst h1
      simp only [subst_refs] at hrefs
      nomatch hrefs
  | cons hd tl ih =>
      cases hrec : build_renaming tl (c + 1) with
      | mk_renaming rs2 rn2 =>
          simp only [build_renaming, hrec] at h
          injection h with h1 h2
          subst h1
          subst h2
          have hnext := build_renaming_next tl (c + 1) rs2 rn2 hrec
          simp only [subst_refs, Bool.or_eq_true_iff] at hrefs
          cases hrefs with
          | inl hl =>
              simp only [occurs_in] at hl
              have hv : v = c := of_decide_eq_true hl
              rw [hv]
              constructor
              · exact Int.le_refl c
              · rw [hnext]
                omega
          | inr hr =>
              obtain ⟨ihl, ihr⟩ := ih (c + 1) rs2 rn2 hrec hr
              omega

/-- capstone: variables in instantiated output either were already in the
    scheme body or are fresh — instantiation never captures and never
    invents variables outside [counter, next) -/
theorem instantiate_output_vars (svars : List Int) (body : Tyx) (counter next : Int)
    (itype : Tyx) (v : Int)
    (h : instantiate (Scheme.mk_scheme svars body) counter = Inst_result.mk_inst itype next)
    (hocc : occurs_in v itype = true) :
    occurs_in v body = true ∨ (counter ≤ v ∧ v < next) := by
  cases hbr : build_renaming svars counter with
  | mk_renaming rs2 rn2 =>
      simp only [instantiate, hbr] at h
      injection h with hity hnext
      subst hity
      subst hnext
      have := rename_vars_from body rs2 v hocc
      cases this with
      | inl hl => exact Or.inl hl
      | inr hr => exact Or.inr (renaming_refs_fresh svars counter rs2 rn2 v hbr hr)

/- ---------- instantiation/substitution commutation ---------- -/

/-- apply a function to every binding type in a substitution, keys
    unchanged — spec-level operation for the commutation theorem, no
    production counterpart (the renaming update exists only in proofs) -/
def map_vals (f : Tyx → Tyx) : Subst → Subst
  | Subst.snil => Subst.snil
  | Subst.scons sid sty stail => Subst.scons sid (f sty) (map_vals f stail)

/-- lookup commutes with map_vals as an option map — keys unchanged,
    values transformed -/
theorem map_vals_lookup (f : Tyx → Tyx) (s : Subst) (k : Int) :
    subst_lookup k (map_vals f s) = (subst_lookup k s).map f := by
  induction s with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [map_vals, subst_lookup]
      split
      · rfl
      · exact ih

/-- keys absent from a substitution mean lookups miss -/
theorem not_bound_lookup_none (s : Subst) (k : Int)
    (h : bound_in k s = false) :
    subst_lookup k s = none := by
  induction s with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [bound_in, Bool.or_eq_false_iff] at h
      simp only [subst_lookup]
      split
      · rename_i hd
        have hsym : k = sid := (of_decide_eq_true hd).symm
        rw [hsym] at h
        simp at h
      · exact ih h.2

/-- renaming a type that mentions no keys is the identity -/
theorem rename_apply_no_keys (t : Tyx) (rs : Subst)
    (h : ∀ x, occurs_in x t = true → subst_lookup x rs = none) :
    rename_apply rs t = t := by
  refine rename_apply.induct rs
    (motive_1 := fun ts => (∀ x, occurs_in_list x ts = true → subst_lookup x rs = none) →
      rename_apply_list rs ts = ts)
    (motive_2 := fun t => (∀ x, occurs_in x t = true → subst_lookup x rs = none) →
      rename_apply rs t = t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t h
  · intro x ov hlook hh
    have := hh x (by simp [occurs_in])
    rw [this] at hlook
    nomatch hlook
  · intro x hlook hh
    simp only [rename_apply, hlook]
  · intro e ih hh
    simp only [rename_apply]
    rw [ih]
    intro v hv
    apply hh
    simp only [occurs_in]
    exact hv
  · intro es ih hh
    simp only [rename_apply]
    rw [ih]
    intro v hv
    apply hh
    simp only [occurs_in]
    exact hv
  · intro args ret iha ihr hh
    simp only [rename_apply]
    have hha : ∀ x, occurs_in_list x args = true → subst_lookup x rs = none := by
      intro x hx
      apply hh
      simp only [occurs_in, Bool.or_eq_true_iff]
      exact Or.inl hx
    have hhr : ∀ x, occurs_in x ret = true → subst_lookup x rs = none := by
      intro x hx
      apply hh
      simp only [occurs_in, Bool.or_eq_true_iff]
      exact Or.inr hx
    rw [iha hha, ihr hhr]
  · intro n xs ih hh
    simp only [rename_apply]
    rw [ih]
    intro v hv
    apply hh
    simp only [occurs_in]
    exact hv
  · intro t2 hvar hlist htuple hfun hcon hh
    cases t2 with
    | tint => rfl
    | tbool => rfl
    | tstr => rfl
    | tunit => rfl
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)
  · intro hh
    rfl
  · intro h2 t2 ih2 ih1 hh
    simp only [rename_apply_list]
    have hh2 : ∀ x, occurs_in x h2 = true → subst_lookup x rs = none := by
      intro x hx
      apply hh
      simp only [occurs_in_list, Bool.or_eq_true_iff]
      exact Or.inl hx
    have hh1 : ∀ x, occurs_in_list x t2 = true → subst_lookup x rs = none := by
      intro x hx
      apply hh
      simp only [occurs_in_list, Bool.or_eq_true_iff]
      exact Or.inr hx
    rw [ih2 hh2, ih1 hh1]

/-- scan miss: a variable unbound in the substitution resolves to itself -/
theorem resolve_unbound_self (x : Int) (σ : Subst) (h : bound_in x σ = false) :
    resolve (Tyx.tvar x) σ = Tyx.tvar x := by
  induction σ with
  | snil => simp only [resolve]
  | scons id ty rest ih =>
      simp only [bound_in, Bool.or_eq_false_iff] at h
      have hne : x ≠ id := by
        intro hc
        rw [hc] at h
        simp at h
      rw [resolve_tvar_skip x id ty rest hne]
      exact ih h.2

/-- a successful lookup witnesses key membership -/
theorem lookup_some_bound (s : Subst) (k : Int) (v : Tyx)
    (h : subst_lookup k s = some v) : bound_in k s = true := by
  induction s with
  | snil => nomatch h
  | scons sid sty stail ih =>
      simp only [subst_lookup] at h
      split at h
      · rename_i hd
        have hks : k = sid := (of_decide_eq_true hd).symm
        subst hks
        simp [bound_in]
      · simp only [bound_in]
        rw [ih h]
        simp

/-- lookup failure means the key is absent -/
theorem lookup_none_not_bound (s : Subst) (k : Int)
    (h : subst_lookup k s = none) : bound_in k s = false := by
  induction s with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [subst_lookup] at h
      split at h
      · nomatch h
      · simp only [bound_in, Bool.or_eq_false_iff]
        rename_i hd
        have hne : k ≠ sid := by
          intro hc
          rw [hc] at hd
          simp at hd
        exact ⟨by simp [hne], ih h⟩

/-- THE COMMUTATION KERNEL: resolution and renaming commute under
    apartness.  A1: renaming keys are not bound in σ (they never scan-hit);
    A2: renaming keys never occur in σ's range (scan outputs never mention
    them).  Both conditions are necessary — without A2 the leak case
    diverges. -/
theorem resolve_rename_commute (rs σ : Subst) (t : Tyx)
    (ha1 : ∀ k, bound_in k rs = true → bound_in k σ = false)
    (ha2 : ∀ k, bound_in k rs = true → subst_refs k σ = false) :
    resolve (rename_apply rs t) σ =
    rename_apply (map_vals (fun ty => resolve ty σ) rs) (resolve t σ) := by
  refine rename_apply.induct rs
    (motive_1 := fun ts => resolve_list (rename_apply_list rs ts) σ =
      rename_apply_list (map_vals (fun ty => resolve ty σ) rs) (resolve_list ts σ))
    (motive_2 := fun t => resolve (rename_apply rs t) σ =
      rename_apply (map_vals (fun ty => resolve ty σ) rs) (resolve t σ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x ov hlook
    have hkey : bound_in x rs = true := lookup_some_bound rs x ov hlook
    have hunb : bound_in x σ = false := ha1 x hkey
    have hself : resolve (Tyx.tvar x) σ = Tyx.tvar x := resolve_unbound_self x σ hunb
    simp only [rename_apply, hlook]
    rw [hself]
    simp only [rename_apply]
    have hml : subst_lookup x (map_vals (fun ty => resolve ty σ) rs) =
        some (resolve ov σ) := by
      rw [map_vals_lookup, hlook]
      rfl
    rw [hml]
  · intro x hlook
    simp only [rename_apply, hlook]
    symm
    apply rename_apply_no_keys
    intro v hv
    rw [map_vals_lookup]
    have hvars := vars_from (Tyx.tvar x) σ v hv
    cases hkv : bound_in v rs with
    | false =>
        rw [not_bound_lookup_none rs v hkv]
        rfl
    | true =>
        exfalso
        cases hvars with
        | inl hinput =>
            simp only [occurs_in] at hinput
            have hvx : v = x := of_decide_eq_true hinput
            have hnb := lookup_none_not_bound rs x hlook
            rw [← hvx] at hnb
            rw [hnb] at hkv
            simp at hkv
        | inr hrange =>
            have := ha2 v hkv
            rw [hrange] at this
            simp at this
  · intro e ih
    simp only [rename_apply, resolve]
    rw [ih]
  · intro es ih
    simp only [rename_apply, resolve]
    rw [ih]
  · intro args ret iha ihr
    simp only [rename_apply, resolve]
    rw [iha, ihr]
  · intro n xs ih
    simp only [rename_apply, resolve]
    rw [ih]
  · intro t2 hvar hlist htuple hfun hcon
    cases t2 with
    | tint => simp only [rename_apply, resolve]
    | tbool => simp only [rename_apply, resolve]
    | tstr => simp only [rename_apply, resolve]
    | tunit => simp only [rename_apply, resolve]
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)
  · simp only [rename_apply_list, resolve_list]
  · intro h2 t2 ih2 ih1
    simp only [rename_apply_list, resolve_list]
    rw [ih2, ih1]

/-- keys of a build_renaming substitution are members of the input
    scheme-variable list — the bridge from freshness to apartness -/
theorem build_renaming_keys (xs : List Int) (c k : Int) (rs : Subst) (rn : Int)
    (h : build_renaming xs c = Renaming.mk_renaming rs rn)
    (hk : bound_in k rs = true) :
    mem_int k xs = true := by
  induction xs generalizing c rs rn with
  | nil =>
      simp only [build_renaming] at h
      injection h with hrs hrn
      subst hrs
      exact Bool.noConfusion hk
  | cons h2 t2 ih =>
      simp only [build_renaming] at h
      cases hrec : build_renaming t2 (c + 1) with
      | mk_renaming rs2 rn2 =>
          rw [hrec] at h
          injection h with hrs hrn
          subst hrs
          simp only [bound_in, Bool.or_eq_true_iff] at hk
          simp only [mem_int, Bool.or_eq_true_iff]
          cases hk with
          | inl hkh =>
              left
              exact decide_eq_true (of_decide_eq_true hkh).symm
          | inr hkt =>
              right
              exact ih (c + 1) rs2 rn2 hrec hkt

/-- the assemble corollary: instantiation commutes with resolution.
    When the scheme variables are apart from σ (unbound in it and absent
    from its range), resolving the instantiated type equals resolving the
    scheme body first and then applying the resolved renaming — the
    connective tissue between the scheme layer and the unification layer. -/
theorem instantiate_resolve_commute (svars : List Int) (body : Tyx) (counter : Int)
    (itype : Tyx) (next : Int) (σ : Subst)
    (h : instantiate (Scheme.mk_scheme svars body) counter = Inst_result.mk_inst itype next)
    (ha1 : ∀ k, mem_int k svars = true → bound_in k σ = false)
    (ha2 : ∀ k, mem_int k svars = true → subst_refs k σ = false) :
    ∃ rs, build_renaming svars counter = Renaming.mk_renaming rs next ∧
      itype = rename_apply rs body ∧
      resolve itype σ =
        rename_apply (map_vals (fun ty => resolve ty σ) rs) (resolve body σ) := by
  cases hrec : build_renaming svars counter with
  | mk_renaming rs rn =>
      have hinst : instantiate (Scheme.mk_scheme svars body) counter =
          Inst_result.mk_inst (rename_apply rs body) rn := by
        simp only [instantiate, hrec]
      rw [hinst] at h
      cases h
      refine ⟨rs, rfl, rfl, ?_⟩
      apply resolve_rename_commute
      · intro k hk
        exact ha1 k (build_renaming_keys svars counter k rs next hrec hk)
      · intro k hk
        exact ha2 k (build_renaming_keys svars counter k rs next hrec hk)

/-! ### algorithm W soundness: the typing judgment

    The specification of type inference: the declarative typing rules
    of the simply-typed lambda calculus with let-polymorphism, as an
    inductive predicate. `InstOf` is the type-instance relation: a type
    is an instance of a scheme when it arises by substituting the
    quantified variables. -/

/-- type-instance relation: t is an instance of ⟨svars, body⟩ when some
    renaming of the quantified variables produces it -/
def InstOf (svars : List Int) (body : Tyx) (t : Tyx) : Prop :=
  ∃ rs : Subst, (∀ k, bound_in k rs = true → mem_int k svars = true) ∧
    rename_apply rs body = t

/-- the declarative typing judgment — the spec that algorithm W must
    satisfy. let-rule quantifies exactly as `generalize` does so the
    algorithm's generalization step matches the rule directly. -/
inductive HasType : Env → Expr → Tyx → Prop where
  | ty_int (e : Env) (n : Int) :
      HasType e (Expr.eint n) Tyx.tint
  | ty_var (e : Env) (x : Int) (svars : List Int) (body t : Tyx) :
      env_lookup x e = some (Scheme.mk_scheme svars body) →
      InstOf svars body t →
      HasType e (Expr.evar x) t
  | ty_lam (e : Env) (x : Int) (body : Expr) (a b : Tyx) :
      HasType (Env.econs x (Scheme.mk_scheme [] a) e) body b →
      HasType e (Expr.elam x body) (Tyx.tfun [a] b)
  | ty_app (e : Env) (f a : Expr) (ta tb : Tyx) :
      HasType e f (Tyx.tfun [ta] tb) →
      HasType e a ta →
      HasType e (Expr.eapp f a) tb
  | ty_let (e : Env) (x : Int) (v body : Expr) (tv tb : Tyx) (svars : List Int) :
      HasType e v tv →
      HasType (Env.econs x (Scheme.mk_scheme svars tv) e) body tb →
      HasType e (Expr.elet x v body) tb

/-- inference of an integer literal is immediately sound -/
theorem w_sound_int (e : Env) (n : Int) (s : Subst) (c : Int) (f : Fuel)
    (t : Tyx) (s' : Subst) (c' : Int)
    (h : w_infer e (Expr.eint n) s c f = some (Wresult.mk_wresult t s' c')) :
    HasType e (Expr.eint n) t := by
  simp only [w_infer] at h
  injection h with hw
  injection hw with ht hs hc
  subst ht
  exact HasType.ty_int e n

/-! ### the counter invariant: boundedness algebra

    Every type variable in play during inference is bounded by the
    threading counter. `below c t` means every variable of `t` is `< c`;
    `subst_below c s` bounds both keys and binding-type variables. The
    algebra here is the separation-style invariant that makes the
    apartness conditions of the commutation kernel hold in practice. -/

/-- all variables of a type are strictly below the counter -/
def below (c : Int) (t : Tyx) : Prop :=
  ∀ v, occurs_in v t = true → v < c

/-- list version -/
def below_list (c : Int) (ts : List Tyx) : Prop :=
  ∀ v, occurs_in_list v ts = true → v < c

/-- every key and every binding-type variable of the substitution is
    strictly below the counter -/
def subst_below (c : Int) : Subst → Prop
  | Subst.snil => True
  | Subst.scons sid sty stail => sid < c ∧ below c sty ∧ subst_below c stail

/-- list version of vars_from: resolution output variables come from the
    input list or the substitution's binding types -/
theorem vars_from_list (ts : List Tyx) (s : Subst) (v : Int) :
    occurs_in_list v (resolve_list ts s) = true →
    occurs_in_list v ts = true ∨ subst_refs v s = true := by
  induction ts with
  | nil =>
      intro hocc
      simp only [resolve_list, occurs_in_list] at hocc
      exact Bool.noConfusion hocc
  | cons h2 t2 ih =>
      intro hocc
      simp only [resolve_list, occurs_in_list, Bool.or_eq_true_iff] at hocc
      cases hocc with
      | inl hh =>
          cases vars_from h2 s v hh with
          | inl hl =>
              exact Or.inl (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inl hl)
          | inr hr => exact Or.inr hr
      | inr hh =>
          cases ih hh with
          | inl hl =>
              exact Or.inl (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inr hl)
          | inr hr => exact Or.inr hr

/-- the empty substitution is trivially bounded -/
theorem subst_below_nil (c : Int) : subst_below c Subst.snil := trivial

/-- occurs_in in a composite type decomposes — tlist case helper -/
theorem below_tlist (c : Int) (e : Tyx) (h : below c e) : below c (Tyx.tlist e) := by
  intro v hv
  simp only [occurs_in] at hv
  exact h v hv

theorem below_tcons (c : Int) (h2 : Tyx) (t2 : List Tyx)
    (hh : below c h2) (ht : below_list c t2) :
    below_list c (h2 :: t2) := by
  intro v hv
  simp only [occurs_in_list, Bool.or_eq_true_iff] at hv
  cases hv with
  | inl hl => exact hh v hl
  | inr hr => exact ht v hr

/-- a variable referenced in a bounded substitution's range is bounded -/
theorem subst_refs_below (v c : Int) (s : Subst)
    (hrange : subst_refs v s = true) (hs : subst_below c s) :
    v < c := by
  induction s with
  | snil => exact Bool.noConfusion hrange
  | scons sid sty stail ih =>
      simp only [subst_refs, Bool.or_eq_true_iff] at hrange
      simp only [subst_below] at hs
      cases hrange with
      | inl hty => exact hs.2.1 v hty
      | inr htail => exact ih htail hs.2.2

/-- resolution preserves boundedness: if the input and the substitution
    are below c, so is the output — scan outputs only draw variables
    from the input or the binding types (vars_from), both bounded -/
theorem below_resolve (c : Int) (t : Tyx) (s : Subst)
    (ht : below c t) (hs : subst_below c s) :
    below c (resolve t s) := by
  intro v hv
  have hvf := vars_from t s v hv
  cases hvf with
  | inl hin => exact ht v hin
  | inr hrange => exact subst_refs_below v c s hrange hs

/-- list version of resolution boundedness -/
theorem below_resolve_list (c : Int) (ts : List Tyx) (s : Subst)
    (ht : below_list c ts) (hs : subst_below c s) :
    below_list c (resolve_list ts s) := by
  intro v hv
  have hvf : occurs_in_list v ts = true ∨ subst_refs v s = true :=
    vars_from_list ts s v hv
  cases hvf with
  | inl hin => exact ht v hin
  | inr hrange => exact subst_refs_below v c s hrange hs

/-- bottom insertion preserves boundedness -/
theorem subst_below_insert (c x : Int) (ty : Tyx) (s : Subst)
    (hx : x < c) (hty : below c ty) (hs : subst_below c s) :
    subst_below c (insert_bottom x ty s) := by
  induction s with
  | snil =>
      simp only [insert_bottom, subst_below]
      exact ⟨hx, hty, trivial⟩
  | scons sid sty stail ih =>
      simp only [insert_bottom, subst_below] at *
      exact ⟨hs.1, hs.2.1, ih hs.2.2⟩

/-- a variable whose resolution output is a bounded tvar is itself
    bounded -/
theorem below_tvar_out (c : Int) (v : Int) (h : below c (Tyx.tvar v)) : v < c := by
  apply h
  simp [occurs_in]

/-- boundedness inversion helpers: a composite type is bounded iff its
    pieces are -/
theorem below_tlist_inv (c : Int) (e : Tyx) (h : below c (Tyx.tlist e)) : below c e := by
  intro v hv
  apply h
  simp only [occurs_in]
  exact hv

theorem below_cons_inv (c : Int) (h2 : Tyx) (t2 : List Tyx)
    (h : below_list c (h2 :: t2)) : below c h2 ∧ below_list c t2 := by
  constructor
  · intro v hv
    apply h
    simp only [occurs_in_list, Bool.or_eq_true_iff]
    exact Or.inl hv
  · intro v hv
    apply h
    simp only [occurs_in_list, Bool.or_eq_true_iff]
    exact Or.inr hv

theorem below_ttuple_inv (c : Int) (es : List Tyx) (h : below c (Tyx.ttuple es)) :
    below_list c es := by
  intro v hv
  apply h
  simp only [occurs_in]
  exact hv

theorem below_tcon_inv (c : Int) (n : String) (xs : List Tyx)
    (h : below c (Tyx.tcon n xs)) : below_list c xs := by
  intro v hv
  apply h
  simp only [occurs_in]
  exact hv

theorem below_tfun_inv (c : Int) (args : List Tyx) (ret : Tyx)
    (h : below c (Tyx.tfun args ret)) : below_list c args ∧ below c ret := by
  constructor
  · intro v hv
    apply h
    simp only [occurs_in, Bool.or_eq_true_iff]
    exact Or.inl hv
  · intro v hv
    apply h
    simp only [occurs_in, Bool.or_eq_true_iff]
    exact Or.inr hv

/-- unification preserves boundedness -/
theorem unify_below (f : Fuel) (c : Int) :
    (∀ a b s s', below c a → below c b → subst_below c s →
      unify a b s f = some s' → subst_below c s') ∧
    (∀ xs ys s s', below_list c xs → below_list c ys → subst_below c s →
      unify_pair_list xs ys s f = some s' → subst_below c s') := by
  induction f with
  | fz =>
      constructor
      · intro a b s s' ha hb hs h
        simp only [unify] at h
        nomatch h
      · intro xs ys s s' ha hb hs h
        simp only [unify_pair_list] at h
        nomatch h
  | fs fp ih =>
      obtain ⟨ihu, ihp⟩ := ih
      constructor
      · intro a b s s' ha hb hs h
        simp only [unify] at h
        split at h
        · rename_i heq
          injection h with hs'
          subst hs'
          exact hs
        · split at h
          · rename_i x bt hra
            split at h
            · nomatch h
            · rename_i hocc
              injection h with hs'
              subst hs'
              have hbres : below c (resolve b s) := below_resolve c b s hb hs
              have hbout : below c (resolve a s) := below_resolve c a s ha hs
              rw [hra] at hbout
              exact subst_below_insert c bt (resolve b s) s
                (below_tvar_out c bt hbout) hbres hs
          · rename_i hnotvar
            split at h
            · rename_i x bt hrb
              split at h
              · nomatch h
              · rename_i hocc
                injection h with hs'
                subst hs'
                have hares : below c (resolve a s) := below_resolve c a s ha hs
                have hbout : below c (resolve b s) := below_resolve c b s hb hs
                rw [hrb] at hbout
                exact subst_below_insert c bt (resolve a s) s
                  (below_tvar_out c bt hbout) hares hs
            · split at h
              · rename_i ea hra
                split at h
                · rename_i eb hrb
                  have harea : below c (resolve a s) := below_resolve c a s ha hs
                  have hbreb : below c (resolve b s) := below_resolve c b s hb hs
                  rw [hra] at harea
                  rw [hrb] at hbreb
                  exact ihu ea eb s s' (below_tlist_inv c ea harea) (below_tlist_inv c eb hbreb) hs h
                · nomatch h
              · rename_i xa hra
                split at h
                · rename_i xb hrb
                  have harea : below c (resolve a s) := below_resolve c a s ha hs
                  have hbreb : below c (resolve b s) := below_resolve c b s hb hs
                  rw [hra] at harea
                  rw [hrb] at hbreb
                  exact ihp xa xb s s' (below_ttuple_inv c xa harea) (below_ttuple_inv c xb hbreb) hs h
                · nomatch h
              · rename_i aa ra2 hra
                split at h
                · rename_i ab rb2 hrb
                  split at h
                  · rename_i ov hpair
                    have harea : below c (resolve a s) := below_resolve c a s ha hs
                    have hbreb : below c (resolve b s) := below_resolve c b s hb hs
                    rw [hra] at harea
                    rw [hrb] at hbreb
                    obtain ⟨haa, hra2⟩ := below_tfun_inv c aa ra2 harea
                    obtain ⟨hab, hrb2⟩ := below_tfun_inv c ab rb2 hbreb
                    have hov : subst_below c ov := ihp aa ab s ov haa hab hs hpair
                    have hb_ra2 : below c (resolve ra2 ov) := below_resolve c ra2 ov hra2 hov
                    have hb_rb2 : below c (resolve rb2 ov) := below_resolve c rb2 ov hrb2 hov
                    exact ihu ra2 rb2 ov s' hra2 hrb2 hov h
                  · nomatch h
                · nomatch h
              · rename_i na xa hra
                split at h
                · rename_i nb xb hrb
                  split at h
                  · rename_i hname
                    have harea : below c (resolve a s) := below_resolve c a s ha hs
                    have hbreb : below c (resolve b s) := below_resolve c b s hb hs
                    rw [hra] at harea
                    rw [hrb] at hbreb
                    exact ihp xa xb s s' (below_tcon_inv c na xa harea) (below_tcon_inv c nb xb hbreb) hs h
                  · nomatch h
                · nomatch h
              · nomatch h
      · intro xs ys s s' hxs hb hs h
        simp only [unify_pair_list] at h
        split at h
        · split at h
          · injection h with hs'
            subst hs'
            exact hs
          · nomatch h
        · split at h
          · nomatch h
          · split at h
            · rename_i ov hhead
              obtain ⟨hhx, htx⟩ := below_cons_inv c _ _ hxs
              obtain ⟨hhy, hty⟩ := below_cons_inv c _ _ hb
              exact ihp _ _ ov s' htx hty (ihu _ _ s ov hhx hhy hs hhead) h
            · nomatch h


/-- boundedness is monotone in the counter -/
theorem below_mono (c c' : Int) (t : Tyx) (h : below c t) (hle : c ≤ c') :
    below c' t := by
  intro v hv
  exact Int.lt_of_lt_of_le (h v hv) hle

theorem below_list_mono (c c' : Int) (ts : List Tyx) (h : below_list c ts) (hle : c ≤ c') :
    below_list c' ts := by
  intro v hv
  exact Int.lt_of_lt_of_le (h v hv) hle

theorem subst_below_mono (c c' : Int) (s : Subst) (h : subst_below c s) (hle : c ≤ c') :
    subst_below c' s := by
  induction s with
  | snil => trivial
  | scons sid sty stail ih =>
      simp only [subst_below] at *
      exact ⟨Int.lt_of_lt_of_le h.1 hle, below_mono c c' sty h.2.1 hle, ih h.2.2⟩

/-- every scheme body in the environment is bounded -/
def env_below (c : Int) : Env → Prop
  | Env.enil => True
  | Env.econs _ (Scheme.mk_scheme _ body) etail => below c body ∧ env_below c etail

/-- looked-up scheme bodies are bounded -/
theorem env_lookup_below (c : Int) (e : Env) (x : Int) (svars : List Int) (body : Tyx)
    (he : env_below c e)
    (h : env_lookup x e = some (Scheme.mk_scheme svars body)) :
    below c body := by
  induction e with
  | enil =>
      nomatch h
  | econs ex esch etail ih =>
      simp only [env_lookup] at h
      split at h
      · rename_i hd
        injection h with hsch
        cases esch with
        | mk_scheme sv b2 =>
            simp only [env_below] at he
            injection hsch with hsv hb
            subst hb
            exact he.1
      · rename_i hd
        cases esch with
        | mk_scheme sv b2 =>
            simp only [env_below] at he
            exact ih he.2 h


/-- build_renaming never decreases the counter -/
theorem build_renaming_counter_mono (xs : List Int) (c : Int) (rs : Subst) (rn : Int)
    (h : build_renaming xs c = Renaming.mk_renaming rs rn) :
    c ≤ rn := by
  induction xs generalizing c rs rn with
  | nil =>
      simp only [build_renaming] at h
      injection h with hrs hrn
      subst hrn
      exact Int.le_refl c
  | cons h2 t2 ih =>
      simp only [build_renaming] at h
      cases hrec : build_renaming t2 (c + 1) with
      | mk_renaming rs2 rn2 =>
          rw [hrec] at h
          cases h
          have hle : c + 1 ≤ rn2 := ih (c + 1) rs2 rn2 hrec
          exact (show c ≤ rn2 from by omega)

/-- instantiation never decreases the counter -/
theorem instantiate_counter_mono (svars : List Int) (body : Tyx) (counter next : Int)
    (itype : Tyx)
    (h : instantiate (Scheme.mk_scheme svars body) counter = Inst_result.mk_inst itype next) :
    counter ≤ next := by
  simp only [instantiate] at h
  cases hrec : build_renaming svars counter with
  | mk_renaming rs rn =>
      rw [hrec] at h
      injection h with hit hnext
      subst hnext
      exact build_renaming_counter_mono svars counter rs rn hrec

/-- instantiation output is bounded by the output counter: input body
    variables are below the input counter (hence below next), and fresh
    variables are below next by build_renaming_fresh — this is the
    boundedness half of instantiate_output_vars -/
theorem instantiate_below (svars : List Int) (body : Tyx) (counter next : Int)
    (itype : Tyx) (c : Int)
    (h : instantiate (Scheme.mk_scheme svars body) counter = Inst_result.mk_inst itype next)
    (hb : below counter body) :
    below next itype := by
  intro v hv
  have hout := instantiate_output_vars svars body counter next itype v h hv
  cases hout with
  | inl hin =>
      exact Int.lt_of_lt_of_le (hb v hin) (instantiate_counter_mono svars body counter next itype h)
  | inr hfresh => exact hfresh.2

/-- a type with no occurrences of any variable is trivially bounded -/
theorem below_of_no_occurs (c : Int) (t : Tyx)
    (h : ∀ v, occurs_in v t = false) : below c t := by
  intro v hv
  rw [h v] at hv
  simp at hv

/-- tint has no variables -/
theorem below_tint (c : Int) : below c Tyx.tint :=
  below_of_no_occurs c Tyx.tint (fun v => by simp [occurs_in])

/-- environment boundedness is monotone -/
theorem env_below_mono (c c' : Int) (e : Env) (h : env_below c e) (hle : c ≤ c') :
    env_below c' e := by
  induction e with
  | enil => trivial
  | econs ex esch etail ih =>
      cases esch with
      | mk_scheme sv b2 =>
          simp only [env_below] at *
          exact ⟨below_mono c c' b2 h.1 hle, ih h.2⟩

/-- extending the environment with a bounded scheme preserves boundedness -/
theorem env_below_cons (c : Int) (x : Int) (body : Tyx) (e : Env)
    (hb : below c body) (he : env_below c e) :
    env_below c (Env.econs x (Scheme.mk_scheme [] body) e) := by
  simp only [env_below]
  exact ⟨hb, he⟩

/-- resolving the environment preserves boundedness -/
theorem env_resolve_below (c : Int) (e : Env) (s : Subst)
    (he : env_below c e) (hs : subst_below c s) :
    env_below c (env_resolve e s) := by
  induction e with
  | enil => trivial
  | econs ex esch etail ih =>
      cases esch with
      | mk_scheme sv b2 =>
          simp only [env_below] at *
          simp only [env_resolve]
          constructor
          · exact below_resolve c b2 s he.1 hs
          · exact ih he.2


theorem w_infer_below (e : Env) (ex : Expr) (s : Subst) (c : Int) (f : Fuel)
    (t : Tyx) (s' : Subst) (c' : Int)
    (he : env_below c e) (hs : subst_below c s)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c')) :
    c ≤ c' ∧ below c' t ∧ subst_below c' s' := by
  induction ex generalizing e s c f t s' c' with
  | eint n =>
      simp only [w_infer] at h
      injection h with hw
      injection hw with ht hs2 hc2
      subst ht
      subst hs2
      subst hc2
      exact ⟨Int.le_refl c, below_tint c, hs⟩
  | evar x =>
      simp only [w_infer] at h
      split at h
      · rename_i sch hlook
        cases sch with
        | mk_scheme svars body =>
            cases hinst : instantiate (Scheme.mk_scheme svars body) c with
            | mk_inst itype next =>
                rw [hinst] at h
                simp only [] at h
                injection h with hw
                injection hw with ht hs2 hc2
                subst hs2
                subst hc2
                have hb : below c body := env_lookup_below c e x svars body he hlook
                subst ht
                refine ⟨?_, ?_, ?_⟩
                · exact instantiate_counter_mono svars body c next itype hinst
                · exact instantiate_below svars body c next itype c hinst hb
                · exact subst_below_mono c next s hs
                    (instantiate_counter_mono svars body c next itype hinst)
      · nomatch h
  | elam x body ih =>
      simp only [w_infer] at h
      split at h
      · rename_i wr hrec
        cases wr with
        | mk_wresult wt ws wc =>
            simp only [] at h
            injection h with hw
            injection hw with ht hs2 hc2
            subst hs2
            subst hc2
            have hfresh : below (c + 1) (Tyx.tvar c) := by
              intro v hv
              simp only [occurs_in] at hv
              have hvc : v = c := of_decide_eq_true hv
              subst hvc
              omega
            have he' : env_below (c + 1) (Env.econs x (mono_scheme (Tyx.tvar c)) e) :=
              env_below_cons (c + 1) x (Tyx.tvar c) e hfresh
                (env_below_mono c (c + 1) e he (by omega))
            have hs' : subst_below (c + 1) s := subst_below_mono c (c + 1) s hs (by omega)
            obtain ⟨hle, hwt, hws⟩ := ih _ _ _ _ _ _ _ he' hs' hrec
            refine ⟨by omega, ?_, hws⟩
            subst ht
            intro v hv
            simp only [occurs_in, Bool.or_eq_true_iff] at hv
            cases hv with
            | inl hl =>
                simp only [occurs_in_list, Bool.or_eq_true_iff] at hl
                cases hl with
                | inl hl2 =>
                    have hb1 : below wc (Tyx.tvar c) := by
                      intro v2 hv2
                      simp only [occurs_in] at hv2
                      have : v2 = c := of_decide_eq_true hv2
                      subst this
                      omega
                    exact below_resolve wc (Tyx.tvar c) ws hb1 hws v hl2
                | inr hr2 => exact Bool.noConfusion hr2
            | inr hr => exact hwt v hr
      · nomatch h
  | eapp ef ea ihf iha =>
      simp only [w_infer] at h
      split at h
      · rename_i wrf hrecf
        cases wrf with
        | mk_wresult wtf wsf wcf =>
            simp only [] at h
            split at h
            · rename_i wra hreca
              cases wra with
              | mk_wresult wta wsa wca =>
                  simp only [] at h
                  split at h
                  · rename_i fs hu
                    injection h with hw
                    injection hw with ht hs2 hc2
                    subst ht
                    subst hs2
                    subst hc2
                    obtain ⟨hlef, hwtf, hwsf⟩ := ihf _ _ _ _ _ _ _ he hs hrecf
                    have he2 : env_below wcf e := env_below_mono c wcf e he hlef
                    obtain ⟨hlea, hwta, hwsa⟩ := iha _ _ _ _ _ _ _ he2 hwsf hreca
                    have hwtf2 : below (wca + 1) wtf :=
                      below_mono wcf (wca + 1) wtf hwtf (by omega)
                    have htarget : below (wca + 1) (Tyx.tfun [wta] (Tyx.tvar wca)) := by
                      intro v hv
                      simp only [occurs_in, Bool.or_eq_true_iff] at hv
                      cases hv with
                      | inl hl =>
                          simp only [occurs_in_list, Bool.or_eq_true_iff] at hl
                          cases hl with
                          | inl hl2 => exact Int.lt_trans (hwta v hl2) (by omega)
                          | inr hr2 => exact Bool.noConfusion hr2
                      | inr hr =>
                          have : v = wca := of_decide_eq_true hr
                          subst this
                          omega
                    have hwsa2 : subst_below (wca + 1) wsa :=
                      subst_below_mono wca (wca + 1) wsa hwsa (by omega)
                    have hfs : subst_below (wca + 1) fs :=
                      (unify_below f (wca + 1)).1 wtf _ wsa fs hwtf2 htarget hwsa2 hu
                    refine ⟨by omega, ?_, hfs⟩
                    intro v hv
                    simp only [occurs_in] at hv
                    have : v = wca := of_decide_eq_true hv
                    subst this
                    omega
                  · nomatch h
            · nomatch h
      · nomatch h
  | elet x bound bbody ihb ihb2 =>
      simp only [w_infer] at h
      split at h
      · rename_i wrv hrecb
        cases wrv with
        | mk_wresult wtv wsv wcv =>
            simp only [] at h
            obtain ⟨hleb, hwtv, hwsv⟩ := ihb _ _ _ _ _ _ _ he hs hrecb
            have hbgen : below wcv (resolve wtv wsv) := below_resolve wcv wtv wsv hwtv hwsv
            have he' : env_below wcv (Env.econs x
                (generalize (env_free_vars (env_resolve e wsv)) (resolve wtv wsv)) e) := by
              simp only [generalize, env_below]
              exact ⟨hbgen, env_below_mono c wcv e he hleb⟩
            have hih2 := ihb2 _ _ wcv _ _ _ _ he' hwsv h
            exact ⟨Int.le_trans hleb hih2.1, hih2.2.1, hih2.2.2⟩
      · nomatch h


/-! ### substitution invariance of typing

    the mega-lemma: typing is closed under substitution.  the var case
    is exactly the commutation kernel — the instance witness composes
    with the substitution.  the apartness needed (scheme variables avoid
    the substitution) is carried as an explicit environment hypothesis;
    in the algorithm-W application it is the protected-variable invariant
    that the counter discipline maintains. -/

/-- a variable strictly below c cannot be a key of a below-c
    substitution; a variable at or above c cannot be referenced either —
    the numeric separation that derives apartness from boundedness -/
theorem not_bound_of_below (c k : Int) (σ : Subst)
    (hs : subst_below c σ) (hk : c ≤ k) :
    bound_in k σ = false := by
  induction σ with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [subst_below] at hs
      simp only [bound_in, Bool.or_eq_false_iff]
      constructor
      · have : k ≠ sid := by omega
        simp [this]
      · exact ih hs.2.2

theorem not_refs_of_below (c k : Int) (σ : Subst)
    (hs : subst_below c σ) (hk : c ≤ k) :
    subst_refs k σ = false := by
  induction σ with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [subst_below] at hs
      simp only [subst_refs, Bool.or_eq_false_iff]
      constructor
      · cases hocc : occurs_in k sty with
        | false => rfl
        | true =>
            exfalso
            have := hs.2.1 k hocc
            omega
      · exact ih hs.2.2


/-- lookup commutes with env_resolve: the resolved environment has the
    same keys, with scheme bodies resolved -/
theorem env_lookup_resolve (x : Int) (e : Env) (σ : Subst) (svars : List Int) (body : Tyx)
    (h : env_lookup x e = some (Scheme.mk_scheme svars body)) :
    env_lookup x (env_resolve e σ) = some (Scheme.mk_scheme svars (resolve body σ)) := by
  induction e with
  | enil => nomatch h
  | econs ex esch etail ih =>
      simp only [env_lookup] at h
      split at h
      · rename_i hd
        injection h with hsch
        subst hsch
        simp only [env_resolve, env_lookup]
        split
        · rfl
        · rename_i hd2
          exfalso
          exact hd2 hd
      · rename_i hd
        cases esch with
        | mk_scheme sv2 b2 =>
            have h2 := ih h
            simp only [env_resolve, env_lookup]
            split
            · rename_i hd3
              exfalso
              exact hd hd3
            · exact h2

/-- map_vals preserves keys: the key membership is unchanged -/
theorem map_vals_bound (f : Tyx → Tyx) (rs : Subst) (k : Int) :
    bound_in k (map_vals f rs) = bound_in k rs := by
  induction rs with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [map_vals, bound_in, ih]


/-- expression contains no let — the lambda fragment.  derivations of
    let-free expressions cannot use the let rule, making substitution
    invariance fully provable for the fragment -/
def no_elet : Expr → Bool
  | Expr.eint _ => true
  | Expr.evar _ => true
  | Expr.elam _ body => no_elet body
  | Expr.eapp f a => no_elet f && no_elet a
  | Expr.elet _ _ _ => false

/-- the let rule never appears in a let-free derivation: the conclusion
    expression shape contradicts the fragment hypothesis -/
theorem no_elet_lam_body (x : Int) (body : Expr) :
    no_elet (Expr.elam x body) = true → no_elet body = true := by
  simp only [no_elet]; intro h; exact h

theorem no_elet_app_left (f a : Expr) :
    no_elet (Expr.eapp f a) = true → no_elet f = true := by
  simp only [no_elet]
  intro h
  exact Bool.and_eq_true_iff.mp h |>.1

theorem no_elet_app_right (f a : Expr) :
    no_elet (Expr.eapp f a) = true → no_elet a = true := by
  simp only [no_elet]
  intro h
  exact Bool.and_eq_true_iff.mp h |>.2

/-- SUBSTITUTION INVARIANCE (apartness form): typing is closed under
    triangular substitution whenever every quantified variable of every
    environment scheme is apart from the substitution — never bound in
    it and never referenced in its range.  the var case is exactly the
    commutation kernel. -/
theorem has_type_subst (σ : Subst) :
    ∀ {e : Env} {ex : Expr} {t : Tyx}, HasType e ex t → no_elet ex = true → triangular σ →
    (∀ x svars body, env_lookup x e = some (Scheme.mk_scheme svars body) →
      ∀ k, mem_int k svars = true → bound_in k σ = false ∧ subst_refs k σ = false) →
    HasType (env_resolve e σ) ex (resolve t σ) := by
  intro e ex t ht
  induction ht with
  | ty_int e2 n =>
      intro hnl htri hapart
      simp only [resolve]
      exact HasType.ty_int _ _
  | ty_var e2 x svars body t2 hlook hinst =>
      intro hnl htri hapart
      obtain ⟨rs, hkeys, hren⟩ := hinst
      have hlook2 := env_lookup_resolve x e2 σ svars body hlook
      have hrw : resolve t2 σ = rename_apply (map_vals (fun ty => resolve ty σ) rs) (resolve body σ) := by
        rw [← hren]
        exact resolve_rename_commute rs σ body
          (fun k hk => (hapart x svars body hlook k (hkeys k hk)).1)
          (fun k hk => (hapart x svars body hlook k (hkeys k hk)).2)
      rw [hrw]
      apply HasType.ty_var _ _ svars (resolve body σ) _ hlook2
      exact ⟨map_vals (fun ty => resolve ty σ) rs,
        (fun k hk => hkeys k (by rw [map_vals_bound] at hk; exact hk)), rfl⟩
  | ty_lam e2 x body a b hh ih =>
      intro hnl htri hapart
      simp only [resolve, resolve_list]
      apply HasType.ty_lam
      apply ih (no_elet_lam_body x body hnl) htri
      intro x2 svars body2 hlook2 k hk
      simp only [env_lookup] at hlook2
      split at hlook2
      · rename_i hd
        injection hlook2 with hsch
        injection hsch with hsv hb2
        subst hsv
        exact Bool.noConfusion hk
      · exact hapart x2 svars body2 hlook2 k hk
  | ty_app e2 f2 a2 ta tb hf2 ha2 ihf iha =>
      intro hnl htri hapart
      have hfun : resolve (Tyx.tfun [ta] tb) σ = Tyx.tfun [resolve ta σ] (resolve tb σ) := by
        simp only [resolve, resolve_list]
      have h1 := ihf (no_elet_app_left f2 a2 hnl) htri hapart
      rw [hfun] at h1
      exact HasType.ty_app _ _ _ (resolve ta σ) (resolve tb σ)
        h1 (iha (no_elet_app_right f2 a2 hnl) htri hapart)
  | ty_let e2 x v body tv tb svars hv2 hb2 ihv ihb =>
      intro hnl htri hapart
      exact Bool.noConfusion hnl


/-! ### the main soundness theorem for the lambda fragment

    monomorphic environments: every scheme quantifies nothing, so the
    apartness conditions are vacuous throughout — the assembly never
    needs the protected-variable invariant.  polymorphic instantiation
    correctness is independently established by instantiate_output_vars
    and instantiate_resolve_commute. -/

/-- every scheme in the environment is monomorphic -/
def env_mono : Env → Prop
  | Env.enil => True
  | Env.econs _ (Scheme.mk_scheme svars _) etail => svars = [] ∧ env_mono etail

/-- mono lookup: looked-up schemes quantify nothing -/
theorem env_mono_lookup (e : Env) (x : Int) (svars : List Int) (body : Tyx)
    (hm : env_mono e)
    (h : env_lookup x e = some (Scheme.mk_scheme svars body)) :
    svars = [] := by
  induction e with
  | enil => nomatch h
  | econs ex esch etail ih =>
      cases esch with
      | mk_scheme sv2 b2 =>
          simp only [env_mono] at hm
          simp only [env_lookup] at h
          split at h
          · injection h with hsch
            injection hsch with hsv hb
            subst hsv
            exact hm.1
          · exact ih hm.2 h

/-- apartness is vacuous for monomorphic environments -/
theorem mono_apart (e : Env) (hm : env_mono e) (σ : Subst) :
    ∀ x svars body, env_lookup x e = some (Scheme.mk_scheme svars body) →
      ∀ k, mem_int k svars = true → bound_in k σ = false ∧ subst_refs k σ = false := by
  intro x svars body hlook k hk
  have hmono := env_mono_lookup e x svars body hm hlook
  subst hmono
  simp [mem_int] at hk

/-- mono extension preserves monomorphicity -/
theorem env_mono_cons (x : Int) (a : Tyx) (e : Env) (hm : env_mono e) :
    env_mono (Env.econs x (Scheme.mk_scheme [] a) e) :=
  ⟨rfl, hm⟩

/-- instantiating a monomorphic scheme is the identity on the body -/
theorem instantiate_mono_body (body : Tyx) (counter : Int) :
    instantiate (Scheme.mk_scheme [] body) counter =
      Inst_result.mk_inst body counter := by
  simp only [instantiate, build_renaming]
  rw [rename_apply_sn]
