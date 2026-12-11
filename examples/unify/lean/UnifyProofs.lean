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

/-- Declarative typing without a restriction on the quantified keys in
    its let rule. Kept as the conclusion of the original soundness theorem. -/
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

/-- Declarative Hindley–Milner typing. A let scheme can quantify only type
    variables that occur in the bound type and are free of the environment. -/
inductive HasTypeHM : Env → Expr → Tyx → Prop where
  | ty_int (e : Env) (n : Int) :
      HasTypeHM e (Expr.eint n) Tyx.tint
  | ty_var (e : Env) (x : Int) (svars : List Int) (body t : Tyx) :
      env_lookup x e = some (Scheme.mk_scheme svars body) →
      InstOf svars body t →
      HasTypeHM e (Expr.evar x) t
  | ty_lam (e : Env) (x : Int) (body : Expr) (a b : Tyx) :
      HasTypeHM (Env.econs x (Scheme.mk_scheme [] a) e) body b →
      HasTypeHM e (Expr.elam x body) (Tyx.tfun [a] b)
  | ty_app (e : Env) (f a : Expr) (ta tb : Tyx) :
      HasTypeHM e f (Tyx.tfun [ta] tb) →
      HasTypeHM e a ta →
      HasTypeHM e (Expr.eapp f a) tb
  | ty_let (e : Env) (x : Int) (v body : Expr) (tv tb : Tyx) (svars : List Int) :
      HasTypeHM e v tv →
      HasTypeHM (Env.econs x (Scheme.mk_scheme svars tv) e) body tb →
      (∀ k, mem_int k svars = true → occurs_in k tv = true ∧
        mem_int k (env_free_vars e) = false) →
      HasTypeHM e (Expr.elet x v body) tb

theorem HasTypeHM.erase {e : Env} {ex : Expr} {t : Tyx} (h : HasTypeHM e ex t) :
    HasType e ex t := by
  induction h with
  | ty_int e n => exact HasType.ty_int e n
  | ty_var e x keys body t hlook hinst => exact HasType.ty_var e x keys body t hlook hinst
  | ty_lam e x b a t _ ih => exact HasType.ty_lam e x b a t ih
  | ty_app e f a ta tb _ _ ihf iha => exact HasType.ty_app e f a ta tb ihf iha
  | ty_let e x v b tv tb keys _ _ _ ihv ihb => exact HasType.ty_let e x v b tv tb keys ihv ihb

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

/-- reresolution lifts to environments pointwise -/
theorem env_reresolve (e : Env) (s s' : Subst) (hext : Extends s' s)
    (htri : triangular s) :
    env_resolve (env_resolve e s) s' = env_resolve e s' := by
  induction e with
  | enil => rfl
  | econs ex esch etail ih =>
      cases esch with
      | mk_scheme sv b2 =>
          simp only [env_resolve]
          have hrer : resolve (resolve b2 s) s' = resolve b2 s' :=
            (reresolve b2 s s' hext htri).symm
          rw [hrer, ih]

/-- mono environments stay mono after resolution -/
theorem env_mono_resolve (e : Env) (σ : Subst) (hm : env_mono e) :
    env_mono (env_resolve e σ) := by
  induction e with
  | enil => trivial
  | econs ex esch etail ih =>
      cases esch with
      | mk_scheme sv b2 =>
          simp only [env_mono] at hm
          simp only [env_resolve, env_mono]
          exact ⟨hm.1, ih hm.2⟩

/-- inference preserves triangularity of the substitution -/
theorem w_infer_triangular (e : Env) (ex : Expr) (s : Subst) (c : Int) (f : Fuel)
    (t : Tyx) (s' : Subst) (c' : Int)
    (htri : triangular s)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c')) :
    triangular s' := by
  induction ex generalizing e s c f t s' c' with
  | eint n =>
      simp only [w_infer] at h
      injection h with hw
      injection hw with ht hs2 hc2
      subst hs2
      exact htri
  | evar x =>
      simp only [w_infer] at h
      split at h
      · injection h with hw
        injection hw with ht hs2 hc2
        subst hs2
        exact htri
      · nomatch h
  | elam x body ih =>
      simp only [w_infer] at h
      split at h
      · rename_i wr hrec
        cases wr with
        | mk_wresult wt ws wc =>
            injection h with hw
            injection hw with ht hs2 hc2
            subst hs2
            exact ih _ _ _ _ _ _ _ htri hrec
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
                  · rename_i fs2 hu
                    have htri1 := ihf _ _ _ _ _ _ _ htri hrecf
                    have htri2 := iha _ _ _ _ _ _ _ htri1 hreca
                    injection h with hw
                    injection hw with ht hs2 hc2
                    subst hs2
                    exact (unify_triangular f).1 _ _ _ _ htri2 hu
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
            have htri1 := ihb _ _ _ _ _ _ _ htri hrecb
            exact ihb2 _ _ _ _ _ _ _ htri1 h
      · nomatch h

/-- inference only extends the substitution -/
theorem w_infer_extends (e : Env) (ex : Expr) (s : Subst) (c : Int) (f : Fuel)
    (t : Tyx) (s' : Subst) (c' : Int)
    (htri : triangular s)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c')) :
    Extends s' s := by
  induction ex generalizing e s c f t s' c' with
  | eint n =>
      simp only [w_infer] at h
      injection h with hw
      injection hw with ht hs2 hc2
      subst hs2
      exact Extends.refl s
  | evar x =>
      simp only [w_infer] at h
      split at h
      · injection h with hw
        injection hw with ht hs2 hc2
        subst hs2
        exact Extends.refl s
      · nomatch h
  | elam x body ih =>
      simp only [w_infer] at h
      split at h
      · rename_i wr hrec
        cases wr with
        | mk_wresult wt ws wc =>
            injection h with hw
            injection hw with ht hs2 hc2
            subst hs2
            exact ih _ _ _ _ _ _ _ htri hrec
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
                  · rename_i fs2 hu
                    have htri1 : triangular wsf :=
                      w_infer_triangular _ _ _ _ _ _ _ _ htri hrecf
                    have hext1 := ihf _ _ _ _ _ _ _ htri hrecf
                    have hext2 := iha _ _ _ _ _ _ _ htri1 hreca
                    have hext3 : Extends fs2 wsa := (unify_extends f).1 _ _ _ _ hu
                    injection h with hw
                    injection hw with ht hs2 hc2
                    subst hs2
                    exact extends_trans (extends_trans hext3 hext2) hext1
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
            have htri1 : triangular wsv :=
              w_infer_triangular _ _ _ _ _ _ _ _ htri hrecb
            have hext1 := ihb _ _ _ _ _ _ _ htri hrecb
            exact extends_trans (ihb2 _ _ _ _ _ _ _ htri1 h) hext1
      · nomatch h

/-- THE MAIN SOUNDNESS THEOREM (lambda fragment, monomorphic
    environments): successful inference produces a typing in the final
    resolved environment. -/
theorem w_sound (e : Env) (ex : Expr) (s : Subst) (c : Int) (f : Fuel)
    (t : Tyx) (s' : Subst) (c' : Int)
    (hnl : no_elet ex = true)
    (htri : triangular s) (hs : subst_below c s)
    (he : env_below c e) (hm : env_mono e)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c')) :
    HasType (env_resolve e s') ex (resolve t s') := by
  induction ex generalizing e s c f t s' c' with
  | eint n =>
      simp only [w_infer] at h
      injection h with hw
      injection hw with ht hs2 hc2
      subst ht
      subst hs2
      simp only [resolve]
      exact HasType.ty_int _ _
  | evar x =>
      simp only [w_infer] at h
      cases hlook : env_lookup x e with
      | none =>
          rw [hlook] at h
          nomatch h
      | some sch =>
          rw [hlook] at h
          simp only [] at h
          cases sch with
          | mk_scheme svars body =>
              cases hinst : instantiate (Scheme.mk_scheme svars body) c with
              | mk_inst itype next =>
                  rw [hinst] at h
                  simp only [] at h
                  injection h with hw
                  injection hw with ht hs2 hc2
                  subst ht
                  subst hs2
                  have hmono := env_mono_lookup e x svars body hm hlook
                  subst hmono
                  rw [instantiate_mono_body body c] at hinst
                  injection hinst with hit hn2
                  subst hit
                  apply HasType.ty_var _ _ [] (resolve body s) _
                  · exact env_lookup_resolve x e s [] body hlook
                  · refine ⟨Subst.snil, ?_, ?_⟩
                    · intro k hk
                      simp [bound_in] at hk
                    · rw [rename_apply_sn]
  | elam x body ih =>
      simp only [w_infer] at h
      cases hrec : w_infer (Env.econs x (mono_scheme (Tyx.tvar c)) e) body s (c + 1) f with
      | none =>
          rw [hrec] at h
          nomatch h
      | some wr =>
          rw [hrec] at h
          cases wr with
          | mk_wresult wt ws wc =>
              simp only [] at h
              injection h with hw
              injection hw with ht hs2 hc2
              subst ht
              subst hs2
              have hnl2 := no_elet_lam_body x body hnl
              have he2 : env_below (c + 1) (Env.econs x (mono_scheme (Tyx.tvar c)) e) := by
                apply env_below_cons
                · intro v hv
                  simp only [occurs_in] at hv
                  have : v = c := of_decide_eq_true hv
                  subst this
                  omega
                · exact env_below_mono c (c + 1) e he (by omega)
              have hm2 : env_mono (Env.econs x (mono_scheme (Tyx.tvar c)) e) :=
                env_mono_cons x (Tyx.tvar c) e hm
              have hih := ih _ _ _ _ _ _ _ hnl2 htri (subst_below_mono c (c + 1) s hs (by omega)) he2 hm2 hrec
              have htri_ws : triangular ws := w_infer_triangular _ _ _ _ _ _ _ _ htri hrec
              have hfun : resolve (Tyx.tfun [resolve (Tyx.tvar c) ws] wt) ws =
                  Tyx.tfun [resolve (Tyx.tvar c) ws] (resolve wt ws) := by
                have hidem : resolve (resolve (Tyx.tvar c) ws) ws = resolve (Tyx.tvar c) ws :=
                  resolve_idem _ _ htri_ws
                simp only [resolve, resolve_list]
                rw [hidem]
              rw [hfun]
              apply HasType.ty_lam
              have henv : env_resolve (Env.econs x (mono_scheme (Tyx.tvar c)) e) ws =
                  Env.econs x (Scheme.mk_scheme [] (resolve (Tyx.tvar c) ws)) (env_resolve e ws) := by
                simp only [env_resolve, mono_scheme]
              rw [henv] at hih
              exact hih
  | eapp ef ea ihf iha =>
      simp only [w_infer] at h
      cases hrecf : w_infer e ef s c f with
      | none =>
          rw [hrecf] at h
          nomatch h
      | some wrf =>
          rw [hrecf] at h
          cases wrf with
          | mk_wresult wtf wsf wcf =>
              simp only [] at h
              cases hreca : w_infer e ea wsf wcf f with
              | none =>
                  rw [hreca] at h
                  nomatch h
              | some wra =>
                  rw [hreca] at h
                  cases wra with
                  | mk_wresult wta wsa wca =>
                      simp only [] at h
                      cases hu : unify wtf (Tyx.tfun [wta] (Tyx.tvar wca)) wsa f with
                      | none =>
                          rw [hu] at h
                          nomatch h
                      | some fs2 =>
                          rw [hu] at h
                          simp only [] at h
                          injection h with hw
                          injection hw with ht hs2 hc2
                          subst ht
                          subst hs2
                          obtain ⟨hlef, hwtf_b, hwsf_b⟩ :=
                            w_infer_below e ef s c f wtf wsf wcf he hs hrecf
                          have he_wcf : env_below wcf e := env_below_mono c wcf e he hlef
                          obtain ⟨hlea, hwta_b, hwsa_b⟩ :=
                            w_infer_below e ea wsf wcf f wta wsa wca he_wcf hwsf_b hreca
                          have htri_wsf : triangular wsf :=
                            w_infer_triangular _ _ _ _ _ _ _ _ htri hrecf
                          have htri_wsa : triangular wsa :=
                            w_infer_triangular _ _ _ _ _ _ _ _ htri_wsf hreca
                          have htri_fs2 : triangular fs2 := (unify_triangular f).1 _ _ _ _ htri_wsa hu
                          have hext_fa : Extends fs2 wsa := (unify_extends f).1 _ _ _ _ hu
                          have hext_af : Extends wsa wsf :=
                            w_infer_extends _ _ _ _ _ _ _ _ htri_wsf hreca
                          have hext_fs : Extends fs2 wsf := extends_trans hext_fa hext_af
                          have hnl_f := no_elet_app_left ef ea hnl
                          have hnl_a := no_elet_app_right ef ea hnl
                          have hih1 := ihf _ _ _ _ _ _ _ hnl_f htri hs he hm hrecf
                          have hih2 := iha _ _ _ _ _ _ _ hnl_a htri_wsf hwsf_b he_wcf hm hreca
                          have hm1 : env_mono (env_resolve e wsf) := env_mono_resolve e wsf hm
                          have hm2 : env_mono (env_resolve e wsa) := env_mono_resolve e wsa hm
                          have hc1 := has_type_subst fs2 hih1 hnl_f htri_fs2
                            (mono_apart (env_resolve e wsf) hm1 fs2)
                          have hc2 := has_type_subst fs2 hih2 hnl_a htri_fs2
                            (mono_apart (env_resolve e wsa) hm2 fs2)
                          have henv1 : env_resolve (env_resolve e wsf) fs2 = env_resolve e fs2 :=
                            env_reresolve e wsf fs2 hext_fs htri_wsf
                          have henv2 : env_resolve (env_resolve e wsa) fs2 = env_resolve e fs2 :=
                            env_reresolve e wsa fs2 hext_fa htri_wsa
                          rw [henv1] at hc1
                          rw [henv2] at hc2
                          have hrer1 : resolve (resolve wtf wsf) fs2 = resolve wtf fs2 :=
                            (reresolve wtf wsf fs2 hext_fs htri_wsf).symm
                          have hrer2 : resolve (resolve wta wsa) fs2 = resolve wta fs2 :=
                            (reresolve wta wsa fs2 hext_fa htri_wsa).symm
                          rw [hrer1] at hc1
                          rw [hrer2] at hc2
                          have hsound : resolve wtf fs2 =
                              resolve (Tyx.tfun [wta] (Tyx.tvar wca)) fs2 :=
                            (unify_sound f).1 wtf _ wsa fs2 htri_wsa hu
                          have hfunshape : resolve (Tyx.tfun [wta] (Tyx.tvar wca)) fs2 =
                              Tyx.tfun [resolve wta fs2] (resolve (Tyx.tvar wca) fs2) := by
                            simp only [resolve, resolve_list]
                          rw [hsound, hfunshape] at hc1
                          exact HasType.ty_app _ _ _ (resolve wta fs2) (resolve (Tyx.tvar wca) fs2)
                            hc1 hc2
  | elet x bound bbody ihb ihb2 =>
      exact Bool.noConfusion hnl



/-- refs over bottom insertion distribute -/
theorem subst_refs_insert_bottom (v x : Int) (ty : Tyx) (s : Subst) :
    subst_refs v (insert_bottom x ty s) = (occurs_in v ty || subst_refs v s) := by
  induction s with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [insert_bottom, subst_refs, ih]
      cases occurs_in v sty <;> cases occurs_in v ty <;> cases subst_refs v stail <;> rfl

/-- keys over bottom insertion distribute -/
theorem bound_in_insert_bottom (v x : Int) (ty : Tyx) (s : Subst) :
    bound_in v (insert_bottom x ty s) = (decide (v = x) || bound_in v s) := by
  induction s with
  | snil =>
      simp only [insert_bottom, bound_in]
  | scons sid sty stail ih =>
      simp only [insert_bottom, bound_in, ih]
      cases decide (v = sid) <;> cases decide (v = x) <;> cases bound_in v stail <;> rfl

/-- contrapositive of vars_from: absent variables stay absent through
    resolution -/
theorem vars_from_neg (t : Tyx) (s : Subst) (v : Int)
    (ht : occurs_in v t = false) (hs : subst_refs v s = false) :
    occurs_in v (resolve t s) = false := by
  cases hocc : occurs_in v (resolve t s) with
  | true =>
      cases vars_from t s v hocc with
      | inl h1 => rw [h1] at ht; nomatch ht
      | inr h2 => rw [h2] at hs; nomatch hs
  | false => rfl

theorem vars_from_list_neg (ts : List Tyx) (s : Subst) (v : Int)
    (ht : occurs_in_list v ts = false) (hs : subst_refs v s = false) :
    occurs_in_list v (resolve_list ts s) = false := by
  cases hocc : occurs_in_list v (resolve_list ts s) with
  | true =>
      cases vars_from_list ts s v hocc with
      | inl h1 => rw [h1] at ht; nomatch ht
      | inr h2 => rw [h2] at hs; nomatch hs
  | false => rfl

/-- occurs_in_list decomposes over cons -/
theorem occurs_in_list_cons (v : Int) (t : Tyx) (ts : List Tyx) :
    occurs_in_list v (t :: ts) = (occurs_in v t || occurs_in_list v ts) := rfl

/-- absence in both sides of a resolved equation componentwise -/
theorem occurs_resolve_tfun_neg (v : Int) (aa : List Tyx) (ra2 : Tyx) (s : Subst)
    (h : occurs_in v (Tyx.tfun aa ra2) = false) :
    occurs_in_list v aa = false ∧ occurs_in v ra2 = false := by
  simp only [occurs_in, Bool.or_eq_false_iff] at h
  exact h

/-- resolution absence transports forward over extension -/
theorem occurs_resolve_extends_neg (t : Tyx) (s s' : Subst) (hext : Extends s' s)
    (htri : triangular s) (v : Int)
    (h1 : occurs_in v (resolve t s) = false) (hrefs : subst_refs v s' = false) :
    occurs_in v (resolve t s') = false := by
  rw [reresolve t s s' hext htri]
  exact vars_from_neg (resolve t s) s' v h1 hrefs

theorem occurs_resolve_list_extends_neg (ts : List Tyx) (s s' : Subst) (hext : Extends s' s)
    (htri : triangular s) (v : Int)
    (h1 : occurs_in_list v (resolve_list ts s) = false) (hrefs : subst_refs v s' = false) :
    occurs_in_list v (resolve_list ts s') = false := by
  rw [reresolve_list ts s s' hext htri]
  exact vars_from_list_neg (resolve_list ts s) s' v h1 hrefs

/-- THE ABSENCE-PRESERVATION THEOREM: variables absent from the resolved
    inputs and from the substitution stay completely absent through
    unification — unification never invents variables.  This is the
    engine of the protected-variable invariant for let-generalization. -/
theorem unify_preserves_absent (f : Fuel) :
    (∀ a b s s', triangular s → unify a b s f = some s' → ∀ v,
      occurs_in v (resolve a s) = false → occurs_in v (resolve b s) = false →
      bound_in v s = false → subst_refs v s = false →
      bound_in v s' = false ∧ subst_refs v s' = false) ∧
    (∀ xs ys s s', triangular s → unify_pair_list xs ys s f = some s' → ∀ v,
      occurs_in_list v (resolve_list xs s) = false → occurs_in_list v (resolve_list ys s) = false →
      bound_in v s = false → subst_refs v s = false →
      bound_in v s' = false ∧ subst_refs v s' = false) := by
  induction f with
  | fz =>
      constructor
      · intro a b s s' htri h v
        simp only [unify] at h
        nomatch h
      · intro xs ys s s' htri h v
        simp only [unify_pair_list] at h
        nomatch h
  | fs fp ih =>
      obtain ⟨ihu, ihp⟩ := ih
      constructor
      · intro a b s s' htri h v ha hb hbound hrefs
        simp only [unify] at h
        split at h
        · rename_i heq
          injection h with hs
          subst hs
          exact ⟨hbound, hrefs⟩
        · split at h
          · rename_i x bt hra
            split at h
            · nomatch h
            · rename_i hocc
              injection h with hs
              subst hs
              constructor
              · rw [bound_in_insert_bottom, Bool.or_eq_false_iff]
                refine ⟨?_, hbound⟩
                have : occurs_in v (Tyx.tvar bt) = false := by rw [← hra]; exact ha
                simp only [occurs_in] at this
                exact this
              · rw [subst_refs_insert_bottom, Bool.or_eq_false_iff]
                exact ⟨hb, hrefs⟩
          · rename_i hnotvar
            split at h
            · rename_i x bt hrb
              split at h
              · nomatch h
              · rename_i hocc
                injection h with hs
                subst hs
                constructor
                · rw [bound_in_insert_bottom, Bool.or_eq_false_iff]
                  refine ⟨?_, hbound⟩
                  have : occurs_in v (Tyx.tvar bt) = false := by rw [← hrb]; exact hb
                  simp only [occurs_in] at this
                  exact this
                · rw [subst_refs_insert_bottom, Bool.or_eq_false_iff]
                  exact ⟨ha, hrefs⟩
            · split at h
              · rename_i ea hra
                split at h
                · rename_i eb hrb
                  have hea : occurs_in v ea = false := by
                    have : occurs_in v (Tyx.tlist ea) = false := by rw [← hra]; exact ha
                    simp only [occurs_in] at this
                    exact this
                  have heb : occurs_in v eb = false := by
                    have : occurs_in v (Tyx.tlist eb) = false := by rw [← hrb]; exact hb
                    simp only [occurs_in] at this
                    exact this
                  have hea2 : occurs_in v (resolve ea s) = false :=
                    vars_from_neg ea s v hea hrefs
                  have heb2 : occurs_in v (resolve eb s) = false :=
                    vars_from_neg eb s v heb hrefs
                  exact ihu ea eb s s' htri h v hea2 heb2 hbound hrefs
                · nomatch h
              · rename_i xa hra
                split at h
                · rename_i xb hrb
                  have hea : occurs_in_list v xa = false := by
                    have : occurs_in v (Tyx.ttuple xa) = false := by rw [← hra]; exact ha
                    simp only [occurs_in] at this
                    exact this
                  have heb : occurs_in_list v xb = false := by
                    have : occurs_in v (Tyx.ttuple xb) = false := by rw [← hrb]; exact hb
                    simp only [occurs_in] at this
                    exact this
                  have hea2 : occurs_in_list v (resolve_list xa s) = false :=
                    vars_from_list_neg xa s v hea hrefs
                  have heb2 : occurs_in_list v (resolve_list xb s) = false :=
                    vars_from_list_neg xb s v heb hrefs
                  exact ihp xa xb s s' htri h v hea2 heb2 hbound hrefs
                · nomatch h
              · rename_i aa ra2 hra
                split at h
                · rename_i ab rb2 hrb
                  split at h
                  · rename_i ov hpair
                    have hnega : occurs_in_list v aa = false ∧ occurs_in v ra2 = false :=
                      occurs_resolve_tfun_neg v aa ra2 s (by rw [← hra]; exact ha)
                    have hnegb : occurs_in_list v ab = false ∧ occurs_in v rb2 = false :=
                      occurs_resolve_tfun_neg v ab rb2 s (by rw [← hrb]; exact hb)
                    have haa : occurs_in_list v (resolve_list aa s) = false :=
                      vars_from_list_neg aa s v hnega.1 hrefs
                    have hab : occurs_in_list v (resolve_list ab s) = false :=
                      vars_from_list_neg ab s v hnegb.1 hrefs
                    obtain ⟨hbo, hro⟩ := ihp aa ab s ov htri hpair v haa hab hbound hrefs
                    have htri_ov : triangular ov := (unify_triangular fp).2 aa ab s ov htri hpair
                    have hext_ov : Extends ov s := (unify_extends fp).2 aa ab s ov hpair
                    have hra2 : occurs_in v (resolve ra2 ov) = false := by
                      have hbase : occurs_in v (resolve ra2 s) = false :=
                        vars_from_neg ra2 s v hnega.2 hrefs
                      exact occurs_resolve_extends_neg ra2 s ov hext_ov htri v hbase hro
                    have hrb2 : occurs_in v (resolve rb2 ov) = false := by
                      have hbase : occurs_in v (resolve rb2 s) = false :=
                        vars_from_neg rb2 s v hnegb.2 hrefs
                      exact occurs_resolve_extends_neg rb2 s ov hext_ov htri v hbase hro
                    exact ihu ra2 rb2 ov s' htri_ov h v hra2 hrb2 hbo hro
                  · nomatch h
                · nomatch h
              · rename_i na xa hra
                split at h
                · rename_i nb xb hrb
                  split at h
                  · rename_i hnames
                    have hea : occurs_in_list v xa = false := by
                      have : occurs_in v (Tyx.tcon na xa) = false := by rw [← hra]; exact ha
                      simp only [occurs_in] at this
                      exact this
                    have heb : occurs_in_list v xb = false := by
                      have : occurs_in v (Tyx.tcon nb xb) = false := by rw [← hrb]; exact hb
                      simp only [occurs_in] at this
                      exact this
                    have hea2 : occurs_in_list v (resolve_list xa s) = false :=
                      vars_from_list_neg xa s v hea hrefs
                    have heb2 : occurs_in_list v (resolve_list xb s) = false :=
                      vars_from_list_neg xb s v heb hrefs
                    exact ihp xa xb s s' htri h v hea2 heb2 hbound hrefs
                  · nomatch h
                · nomatch h
              · nomatch h
      · intro xs ys s s' htri h v ha hb hbound hrefs
        cases xs with
        | nil =>
            simp only [unify_pair_list] at h
            cases ys with
            | nil =>
                injection h with hs
                subst hs
                exact ⟨hbound, hrefs⟩
            | cons y2 yt =>
                nomatch h
        | cons x2 xt =>
            cases ys with
            | nil =>
                simp only [unify_pair_list] at h
                nomatch h
            | cons y2 yt =>
                simp only [unify_pair_list] at h
                split at h
                · rename_i ov hpair
                  have hax : occurs_in v (resolve x2 s) = false ∧
                      occurs_in_list v (resolve_list xt s) = false := by
                    have h1 := ha
                    simp only [resolve_list, occurs_in_list, Bool.or_eq_false_iff] at h1
                    exact h1
                  have hby : occurs_in v (resolve y2 s) = false ∧
                      occurs_in_list v (resolve_list yt s) = false := by
                    have h1 := hb
                    simp only [resolve_list, occurs_in_list, Bool.or_eq_false_iff] at h1
                    exact h1
                  obtain ⟨hbo, hro⟩ := ihu x2 y2 s ov htri hpair v hax.1 hby.1 hbound hrefs
                  have htri_ov : triangular ov := (unify_triangular fp).1 x2 y2 s ov htri hpair
                  have hext_ov : Extends ov s := (unify_extends fp).1 x2 y2 s ov hpair
                  have haxt2 : occurs_in_list v (resolve_list xt ov) = false :=
                    occurs_resolve_list_extends_neg xt s ov hext_ov htri v hax.2 hro
                  have hbyt2 : occurs_in_list v (resolve_list yt ov) = false :=
                    occurs_resolve_list_extends_neg yt s ov hext_ov htri v hby.2 hro
                  exact ihp xt yt ov s' htri_ov h v haxt2 hbyt2 hbo hro
                · nomatch h


/-! ### free-variable algebra — scaffolding for the protected-variable
    invariant (let-generalization soundness) -/

/-- membership in a cons of integers decomposes -/
theorem mem_int_cons (x h : Int) (t : List Int) :
    mem_int x (h :: t) = (decide (h = x) || mem_int x t) := rfl

/-- membership over integer append distributes -/
theorem mem_append_int (x : Int) (xs ys : List Int) :
    mem_int x (append_int xs ys) = (mem_int x xs || mem_int x ys) := by
  induction xs with
  | nil => rfl
  | cons h2 t2 ih =>
      simp only [append_int, mem_int, ih, Bool.or_assoc]

/-- membership in a deduplicated list is membership in the list -/
theorem mem_dedupe_int (x : Int) (xs : List Int) :
    mem_int x (dedupe_int xs) = mem_int x xs := by
  induction xs with
  | nil => rfl
  | cons h2 t2 ih =>
      simp only [dedupe_int, mem_int]
      split
      · rename_i hmem
        rw [ih]
        cases hdec : decide (h2 = x) with
        | true =>
            have hx2 : h2 = x := of_decide_eq_true hdec
            rw [hx2] at hmem
            rw [Bool.true_or]
            exact hmem
        | false =>
            rw [Bool.false_or]
      · simp only [mem_int]
        rw [ih]

/-- filter_not_in membership is the difference of memberships -/
theorem mem_filter_not_in (x : Int) (excluded candidates : List Int) :
    mem_int x (filter_not_in excluded candidates) = true ↔
    mem_int x candidates = true ∧ mem_int x excluded = false := by
  induction candidates with
  | nil =>
      simp only [filter_not_in, mem_int]
      exact ⟨fun h => Bool.noConfusion h, fun h => h.1⟩
  | cons h2 t2 ih =>
      simp only [filter_not_in]
      cases hex : mem_int h2 excluded with
      | true =>
          rw [if_pos rfl]
          rw [mem_int_cons]
          constructor
          · intro hx
            have hxm := ih.mp hx
            refine ⟨?_, hxm.2⟩
            cases hdec : decide (h2 = x) with
            | true =>
                have hx2 : h2 = x := of_decide_eq_true hdec
                rw [hx2] at hex
                rw [hxm.2] at hex
                nomatch hex
            | false =>
                simp only [hdec, Bool.false_or]
                exact hxm.1
          · intro hc
            apply ih.mpr
            cases hdec : decide (h2 = x) with
            | true =>
                have hx2 : h2 = x := of_decide_eq_true hdec
                rw [hx2] at hex
                rw [hc.2] at hex
                nomatch hex
            | false =>
                rw [hdec, Bool.false_or] at hc
                exact ⟨hc.1, hc.2⟩
      | false =>
          have hn : ¬(mem_int h2 excluded = true) := fun hh => by
            rw [hh] at hex
            nomatch hex
          rw [if_neg Bool.noConfusion]
          rw [mem_int_cons]
          simp only [mem_int_cons, Bool.or_eq_true_iff]
          constructor
          · intro hx
            cases hx with
            | inl hd =>
                refine ⟨Or.inl hd, ?_⟩
                have hx2 : h2 = x := of_decide_eq_true hd
                rw [hx2] at hex
                exact hex
            | inr hm =>
                have hxm := ih.mp hm
                exact ⟨Or.inr hxm.1, hxm.2⟩
          · intro hc
            cases hc.1 with
            | inl hd => exact Or.inl hd
            | inr hm => exact Or.inr (ih.mpr ⟨hm, hc.2⟩)

/-- occurs check coincides with free-variable membership -/
theorem occurs_mem_free_vars (t : Tyx) (v : Int) :
    occurs_in v t = mem_int v (free_vars t) := by
  refine free_vars.induct
    (motive_1 := fun ts => occurs_in_list v ts = mem_int v (free_vars_list ts))
    (motive_2 := fun t2 => occurs_in v t2 = mem_int v (free_vars t2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro id
    simp only [occurs_in, free_vars, mem_int, Bool.or_false]
    by_cases h : v = id
    · subst h
      simp
    · have h2 : ¬(id = v) := fun hh => h hh.symm
      simp only [decide_eq_false h, decide_eq_false h2]
  · intro e ih
    simp only [occurs_in, free_vars, ih]
  · intro es ih
    simp only [occurs_in, free_vars, ih]
  · intro args ret ih1 ih2
    simp only [occurs_in, free_vars, mem_append_int, ih1, ih2]
  · intro n xs ih
    simp only [occurs_in, free_vars, ih]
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
    simp only [occurs_in_list, free_vars_list, mem_append_int, ih2, ih1]

theorem occurs_list_mem_free_vars_list (ts : List Tyx) (v : Int) :
    occurs_in_list v ts = mem_int v (free_vars_list ts) := by
  induction ts with
  | nil => rfl
  | cons h2 t2 ih =>
      simp only [occurs_in_list, free_vars_list, mem_append_int, occurs_mem_free_vars, ih]


/-- env free variables decompose over cons -/
theorem mem_env_free_vars_cons (v x : Int) (sch : Scheme) (e : Env) :
    mem_int v (env_free_vars (Env.econs x sch e)) =
      (mem_int v (scheme_free_vars sch) || mem_int v (env_free_vars e)) := by
  simp only [env_free_vars, mem_append_int]

/-- scheme free variables are body variables minus quantified ones -/
theorem mem_scheme_free_vars (v : Int) (svars : List Int) (body : Tyx) :
    mem_int v (scheme_free_vars (Scheme.mk_scheme svars body)) = true ↔
    mem_int v (free_vars body) = true ∧ mem_int v svars = false := by
  simp only [scheme_free_vars]
  exact mem_filter_not_in v svars (free_vars body)

/-- occurs in a type iff free-variable membership, boolean forwards -/
theorem occurs_of_mem_free_vars (t : Tyx) (v : Int)
    (h : mem_int v (free_vars t) = true) : occurs_in v t = true := by
  rw [occurs_mem_free_vars]
  exact h

theorem mem_free_vars_of_occurs (t : Tyx) (v : Int)
    (h : occurs_in v t = true) : mem_int v (free_vars t) = true := by
  rw [← occurs_mem_free_vars]
  exact h

/-- generalized variables are exactly the non-env-free type variables -/
theorem mem_generalize_svars (env_free : List Int) (t : Tyx) (v : Int) :
    mem_int v (match generalize env_free t with | Scheme.mk_scheme sv _ => sv) = true ↔
    occurs_in v t = true ∧ mem_int v env_free = false := by
  simp only [generalize]
  rw [mem_dedupe_int]
  constructor
  · intro h
    have hf := mem_filter_not_in v env_free (free_vars t)
    constructor
    · apply occurs_of_mem_free_vars
      exact (hf.mp h).1
    · exact (hf.mp h).2
  · intro h
    apply (mem_filter_not_in v env_free (free_vars t)).mpr
    exact ⟨mem_free_vars_of_occurs t v h.1, h.2⟩


/-- every quantified variable gets bound by the renaming -/
theorem build_renaming_binds (xs : List Int) (c k : Int) (rs : Subst) (rn : Int)
    (h : build_renaming xs c = Renaming.mk_renaming rs rn)
    (hk : mem_int k xs = true) :
    bound_in k rs = true := by
  induction xs generalizing c rs rn with
  | nil =>
      simp only [mem_int] at hk
      nomatch hk
  | cons h2 t2 ih =>
      simp only [build_renaming] at h
      cases hrec : build_renaming t2 (c + 1) with
      | mk_renaming rs2 rn2 =>
          rw [hrec] at h
          simp only [] at h
          injection h with hrs hrn
          subst hrs
          subst hrn
          simp only [mem_int, Bool.or_eq_true_iff] at hk
          cases hk with
          | inl hd =>
              have hx2 : h2 = k := of_decide_eq_true hd
              subst hx2
              simp [bound_in]
          | inr hm =>
              have hb := ih _ _ _ hrec hm
              simp only [bound_in]
              exact Bool.or_eq_true_iff.mpr (Or.inr hb)

/-- sharp rename classification: output variables are either input
    variables that survive unrenamed, or renaming-value variables -/
theorem rename_vars_from_sharp (t : Tyx) (s : Subst) (v : Int) :
    occurs_in v (rename_apply s t) = true →
    (occurs_in v t = true ∧ bound_in v s = false) ∨ subst_refs v s = true := by
  refine rename_apply.induct s
    (motive_1 := fun ts => occurs_in_list v (rename_apply_list s ts) = true →
      (occurs_in_list v ts = true ∧ bound_in v s = false) ∨ subst_refs v s = true)
    (motive_2 := fun t2 => occurs_in v (rename_apply s t2) = true →
      (occurs_in v t2 = true ∧ bound_in v s = false) ∨ subst_refs v s = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x ov hlook hocc
    simp only [rename_apply, hlook] at hocc
    exact Or.inr (subst_lookup_refs s x ov v hlook hocc)
  · intro x hlook hocc
    simp only [rename_apply, hlook] at hocc
    simp only [occurs_in] at hocc
    have hb : bound_in x s = false := lookup_none_not_bound s x hlook
    have hvx : v = x := of_decide_eq_true hocc
    subst hvx
    exact Or.inl ⟨by simp [occurs_in], hb⟩
  · intro e ih hocc
    simp only [rename_apply] at hocc
    cases ih hocc with
    | inl hl => exact Or.inl hl
    | inr hr => exact Or.inr hr
  · intro es ih hocc
    simp only [rename_apply] at hocc
    cases ih hocc with
    | inl hl => exact Or.inl hl
    | inr hr => exact Or.inr hr
  · intro args ret iha ihr hocc
    simp only [rename_apply, occurs_in, Bool.or_eq_true_iff] at hocc
    cases hocc with
    | inl hl =>
        cases iha hl with
        | inl h2 =>
            exact Or.inl ⟨by
              simp only [occurs_in, Bool.or_eq_true_iff]
              exact Or.inl h2.1, h2.2⟩
        | inr h2 => exact Or.inr h2
    | inr hr =>
        cases ihr hr with
        | inl h2 =>
            exact Or.inl ⟨by
              simp only [occurs_in, Bool.or_eq_true_iff]
              exact Or.inr h2.1, h2.2⟩
        | inr h2 => exact Or.inr h2
  · intro n xs ih hocc
    simp only [rename_apply] at hocc
    cases ih hocc with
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
    | inl hl =>
        cases ih2 hl with
        | inl h3 =>
            exact Or.inl ⟨by
              simp only [occurs_in_list, Bool.or_eq_true_iff]
              exact Or.inl h3.1, h3.2⟩
        | inr h3 => exact Or.inr h3
    | inr hr =>
        cases ih1 hr with
        | inl h3 =>
            exact Or.inl ⟨by
              simp only [occurs_in_list, Bool.or_eq_true_iff]
              exact Or.inr h3.1, h3.2⟩
        | inr h3 => exact Or.inr h3


/-- sharp instantiation classification: output variables are either
    non-quantified body variables or fresh counter variables -/
theorem instantiate_output_sharp (svars : List Int) (body : Tyx) (counter next : Int)
    (itype : Tyx) (v : Int)
    (h : instantiate (Scheme.mk_scheme svars body) counter = Inst_result.mk_inst itype next)
    (hocc : occurs_in v itype = true) :
    (occurs_in v body = true ∧ mem_int v svars = false) ∨ (counter ≤ v ∧ v < next) := by
  simp only [instantiate] at h
  cases hbr : build_renaming svars counter with
  | mk_renaming rs2 rn2 =>
      rw [hbr] at h
      simp only [] at h
      injection h with hit hn
      subst hit
      subst hn
      cases rename_vars_from_sharp body rs2 v hocc with
      | inl hl =>
          left
          refine ⟨hl.1, ?_⟩
          cases hmem : mem_int v svars with
          | true =>
              have hb := build_renaming_binds svars counter v rs2 rn2 hbr hmem
              rw [hb] at hl
              exact hl.2
          | false => rfl
      | inr hr =>
          exact Or.inr (renaming_refs_fresh svars counter rs2 rn2 v hbr hr)


/-- resolution of an unbound variable is itself -/
theorem resolve_tvar_of_unbound (s : Subst) (v : Int) (hb : bound_in v s = false) :
    resolve (Tyx.tvar v) s = Tyx.tvar v := by
  induction s with
  | snil => simp only [resolve]
  | scons sid sty stail ih =>
      simp only [bound_in, Bool.or_eq_false_iff] at hb
      obtain ⟨hd, htl⟩ := hb
      have hdec : decide (v = sid) = false := hd
      simp only [resolve, hdec]
      exact ih htl

/-- occurrences of unbound variables survive resolution -/
theorem occurs_resolve_survives (t : Tyx) (s : Subst) (v : Int)
    (hocc : occurs_in v t = true) (hb : bound_in v s = false) :
    occurs_in v (resolve t s) = true := by
  refine resolve.induct
    (motive1 := fun ts s' => occurs_in_list v ts = true → bound_in v s' = false →
      occurs_in_list v (resolve_list ts s') = true)
    (motive2 := fun t2 s' => occurs_in v t2 = true → bound_in v s' = false →
      occurs_in v (resolve t2 s') = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t s hocc hb
  · intro s' h1
    simp only [occurs_in_list] at h1
    nomatch h1
  · intro s' h2 t2 ih2 ih1 hocc2 hb2
    simp only [occurs_in_list, Bool.or_eq_true_iff] at hocc2
    simp only [resolve_list, occurs_in_list, Bool.or_eq_true_iff]
    cases hocc2 with
    | inl hl => exact Or.inl (ih2 hl hb2)
    | inr hr => exact Or.inr (ih1 hr hb2)
  · intro x' hocc2 hb2
    simp only [resolve]
    exact hocc2
  · intro x' sid sty stail hdec ih hocc2 hb2
    exfalso
    simp only [occurs_in] at hocc2
    have hvx : v = x' := of_decide_eq_true hocc2
    have hxs : x' = sid := of_decide_eq_true hdec
    subst hvx
    subst hxs
    simp only [bound_in, decide_eq_true rfl, Bool.true_or] at hb2
    nomatch hb2
  · intro x' sid sty stail hdec ih hocc2 hb2
    have hd : decide (x' = sid) = false := by
      cases h2 : decide (x' = sid) <;> simp_all
    simp only [resolve, hd]
    apply ih hocc2
    simp only [bound_in, Bool.or_eq_false_iff] at hb2
    exact hb2.2
  · intro s' e ih hocc2 hb2
    simp only [occurs_in] at hocc2
    simp only [resolve, occurs_in]
    exact ih hocc2 hb2
  · intro s' es ih hocc2 hb2
    simp only [occurs_in] at hocc2
    simp only [resolve, occurs_in]
    exact ih hocc2 hb2
  · intro s' args ret iha ihr hocc2 hb2
    simp only [occurs_in, Bool.or_eq_true_iff] at hocc2
    simp only [resolve, occurs_in, Bool.or_eq_true_iff]
    cases hocc2 with
    | inl hl => exact Or.inl (iha hl hb2)
    | inr hr => exact Or.inr (ihr hr hb2)
  · intro s' n xs ih hocc2 hb2
    simp only [occurs_in] at hocc2
    simp only [resolve, occurs_in]
    exact ih hocc2 hb2
  · intro t2 s' hvar hlist htuple hfun hcon hocc2 hb2
    cases t2 with
    | tint => simp only [occurs_in] at hocc2; nomatch hocc2
    | tbool => simp only [occurs_in] at hocc2; nomatch hocc2
    | tstr => simp only [occurs_in] at hocc2; nomatch hocc2
    | tunit => simp only [occurs_in] at hocc2; nomatch hocc2
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)



/-- scheme free variables of a looked-up entry are environment free variables -/
theorem mem_env_free_of_lookup (e : Env) (x : Int) (sch : Scheme) (v : Int)
    (hlook : env_lookup x e = some sch)
    (hmem : mem_int v (scheme_free_vars sch) = true) :
    mem_int v (env_free_vars e) = true := by
  induction e with
  | enil => nomatch hlook
  | econs ex esch etail ih =>
      simp only [env_lookup] at hlook
      split at hlook
      · injection hlook with hsch
        subst hsch
        simp only [env_free_vars, mem_append_int]
        rw [hmem]
        rfl
      · simp only [env_free_vars, mem_append_int, Bool.or_eq_true_iff]
        exact Or.inr (ih hlook)

/-- mono scheme free variables are the body variables -/
theorem mem_scheme_free_mono (v : Int) (a : Tyx) :
    mem_int v (scheme_free_vars (mono_scheme a)) = mem_int v (free_vars a) := by
  simp only [mono_scheme, scheme_free_vars]
  cases hmem : mem_int v (free_vars a) with
  | true =>
      have hf := (mem_filter_not_in v [] (free_vars a)).mpr ⟨hmem, rfl⟩
      rw [hf]
  | false =>
      cases hfil : mem_int v (filter_not_in [] (free_vars a)) with
      | true =>
          have hf := (mem_filter_not_in v [] (free_vars a)).mp hfil
          rw [hf.1] at hmem
          nomatch hmem
      | false => rfl

/-- THE PROTECTED-VARIABLE INVARIANT: variables in P (numerically below
    the starting counter, absent from the starting substitution and from
    the environment's free variables) never appear in inferred types,
    never enter substitution values, and never get bound — inference is
    completely transparent to them.  This is the engine of
    let-generalization soundness. -/
theorem w_infer_prot (P : List Int) (e : Env) (ex : Expr) (s : Subst) (c : Int) (f : Fuel)
    (t : Tyx) (s' : Subst) (c' : Int)
    (htri : triangular s) (hs : subst_below c s) (he : env_below c e)
    (hPnum : ∀ v, mem_int v P = true → v < c)
    (hPsubst : ∀ v, mem_int v P = true → bound_in v s = false ∧ subst_refs v s = false)
    (hPenv : ∀ v, mem_int v P = true → mem_int v (env_free_vars e) = false)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c')) :
    ∀ v, mem_int v P = true →
      occurs_in v t = false ∧ subst_refs v s' = false ∧ bound_in v s' = false := by
  induction ex generalizing e s c f t s' c' with
  | eint n =>
      simp only [w_infer] at h
      injection h with hw
      injection hw with ht hs2 hc2
      subst ht
      subst hs2
      intro v hmem
      exact ⟨rfl, (hPsubst v hmem).2, (hPsubst v hmem).1⟩
  | evar x =>
      simp only [w_infer] at h
      cases hlook : env_lookup x e with
      | none =>
          rw [hlook] at h
          nomatch h
      | some sch =>
          rw [hlook] at h
          simp only [] at h
          cases sch with
          | mk_scheme svars body =>
              cases hinst : instantiate (Scheme.mk_scheme svars body) c with
              | mk_inst itype next =>
                  rw [hinst] at h
                  simp only [] at h
                  injection h with hw
                  injection hw with ht hs2 hc2
                  subst ht
                  subst hs2
                  intro v hmem
                  refine ⟨?_, (hPsubst v hmem).2, (hPsubst v hmem).1⟩
                  cases hocc : occurs_in v itype with
                  | true =>
                      exfalso
                      cases instantiate_output_sharp svars body c next itype v hinst hocc with
                      | inl hl =>
                          have hfree : mem_int v (free_vars body) = true :=
                            mem_free_vars_of_occurs body v hl.1
                          have hsf : mem_int v (scheme_free_vars (Scheme.mk_scheme svars body)) = true :=
                            (mem_scheme_free_vars v svars body).mpr ⟨hfree, hl.2⟩
                          have hef := mem_env_free_of_lookup e x _ v hlook hsf
                          have hno := hPenv v hmem
                          rw [hef] at hno
                          nomatch hno
                      | inr hr =>
                          have hlt := hPnum v hmem
                          omega
                  | false => rfl
  | elam x body ih =>
      simp only [w_infer] at h
      cases hrec : w_infer (Env.econs x (mono_scheme (Tyx.tvar c)) e) body s (c + 1) f with
      | none =>
          rw [hrec] at h
          nomatch h
      | some wr =>
          rw [hrec] at h
          cases wr with
          | mk_wresult wt ws wc =>
              simp only [] at h
              injection h with hw
              injection hw with ht hs2 hc2
              subst ht
              subst hs2
              have he2 : env_below (c + 1) (Env.econs x (mono_scheme (Tyx.tvar c)) e) := by
                apply env_below_cons
                · intro v2 hv2
                  simp only [occurs_in] at hv2
                  have : v2 = c := of_decide_eq_true hv2
                  subst this
                  omega
                · exact env_below_mono c (c + 1) e he (by omega)
              have hPenv2 : ∀ v, mem_int v P = true →
                  mem_int v (env_free_vars (Env.econs x (mono_scheme (Tyx.tvar c)) e)) = false := by
                intro v hmem
                simp only [env_free_vars, mem_append_int, Bool.or_eq_false_iff]
                refine ⟨?_, hPenv v hmem⟩
                rw [mem_scheme_free_mono]
                cases hfm : mem_int v (free_vars (Tyx.tvar c)) with
                | true =>
                    exfalso
                    have hocc : occurs_in v (Tyx.tvar c) = true :=
                      occurs_of_mem_free_vars _ v hfm
                    simp only [occurs_in] at hocc
                    have hvc : v = c := of_decide_eq_true hocc
                    have hlt := hPnum v hmem
                    omega
                | false => rfl
              have hih := ih _ _ _ _ _ _ _ htri (subst_below_mono c (c + 1) s hs (by omega)) he2
                (fun v hv => by have := hPnum v hv; omega) hPsubst hPenv2 hrec
              intro v hmem
              obtain ⟨ho, hr, hb⟩ := hih v hmem
              refine ⟨?_, hr, hb⟩
              cases hbig : occurs_in v (Tyx.tfun [resolve (Tyx.tvar c) ws] wt) with
              | true =>
                  exfalso
                  simp only [occurs_in, occurs_in_list, Bool.or_eq_true_iff] at hbig
                  cases hbig with
                  | inl h1 =>
                      cases h1 with
                      | inl hocc2 =>
                          have hf := vars_from (Tyx.tvar c) ws v hocc2
                          cases hf with
                          | inl hin =>
                              simp only [occurs_in] at hin
                              have hvc : v = c := of_decide_eq_true hin
                              have hlt := hPnum v hmem
                              omega
                          | inr hr2 =>
                              rw [hr2] at hr
                              nomatch hr
                      | inr hnil =>
                          nomatch hnil
                  | inr h2 =>
                      rw [h2] at ho
                      nomatch ho
              | false => rfl
  | eapp ef ea ihf iha =>
      simp only [w_infer] at h
      cases hrecf : w_infer e ef s c f with
      | none =>
          rw [hrecf] at h
          nomatch h
      | some wrf =>
          rw [hrecf] at h
          cases wrf with
          | mk_wresult wtf wsf wcf =>
              simp only [] at h
              cases hreca : w_infer e ea wsf wcf f with
              | none =>
                  rw [hreca] at h
                  nomatch h
              | some wra =>
                  rw [hreca] at h
                  cases wra with
                  | mk_wresult wta wsa wca =>
                      simp only [] at h
                      cases hu : unify wtf (Tyx.tfun [wta] (Tyx.tvar wca)) wsa f with
                      | none =>
                          rw [hu] at h
                          nomatch h
                      | some fs2 =>
                          rw [hu] at h
                          simp only [] at h
                          injection h with hw
                          injection hw with ht hs2 hc2
                          subst ht
                          subst hs2
                          obtain ⟨hlef, hwtfb, hwsfb⟩ :=
                            w_infer_below e ef s c f wtf wsf wcf he hs hrecf
                          have htri1 : triangular wsf :=
                            w_infer_triangular _ _ _ _ _ _ _ _ htri hrecf
                          have hPnum1 : ∀ v, mem_int v P = true → v < wcf :=
                            fun v hv => by have := hPnum v hv; omega
                          obtain ⟨hle2, hwtab, hwsab⟩ :=
                            w_infer_below e ea wsf wcf f wta wsa wca
                              (env_below_mono c wcf e he hlef) hwsfb hreca
                          have htri2 : triangular wsa :=
                            w_infer_triangular _ _ _ _ _ _ _ _ htri1 hreca
                          have hPsubst1 : ∀ v, mem_int v P = true →
                              bound_in v wsf = false ∧ subst_refs v wsf = false :=
                            fun v hv =>
                              ⟨(ihf _ _ _ _ _ _ _ htri hs he hPnum hPsubst hPenv hrecf v hv).2.2,
                               (ihf _ _ _ _ _ _ _ htri hs he hPnum hPsubst hPenv hrecf v hv).2.1⟩
                          have hPnum2 : ∀ v, mem_int v P = true → v < wca :=
                            fun v hv => by have := hPnum v hv; omega
                          have hih1 := ihf _ _ _ _ _ _ _ htri hs he hPnum hPsubst hPenv hrecf
                          have hih2 := iha _ _ _ _ _ _ _ htri1 hwsfb (env_below_mono c wcf e he hlef) hPnum1 hPsubst1 hPenv hreca
                          intro v hmem
                          obtain ⟨hof, hrf, hbf⟩ := hih1 v hmem
                          obtain ⟨hoa, hra, hba⟩ := hih2 v hmem
                          have hain : occurs_in v (resolve wtf wsa) = false :=
                            vars_from_neg wtf wsa v hof hra
                          have hbin : occurs_in v (resolve (Tyx.tfun [wta] (Tyx.tvar wca)) wsa) = false := by
                            have hraw : occurs_in v (Tyx.tfun [wta] (Tyx.tvar wca)) = false := by
                              cases hb3 : occurs_in v (Tyx.tfun [wta] (Tyx.tvar wca)) with
                              | true =>
                                  exfalso
                                  simp only [occurs_in, occurs_in_list, Bool.or_eq_true_iff] at hb3
                                  cases hb3 with
                                  | inl h1 =>
                                      cases h1 with
                                      | inl h4 =>
                                          rw [h4] at hoa
                                          nomatch hoa
                                      | inr h5 =>
                                          nomatch h5
                                  | inr h2 =>
                                      have hvca : v = wca := of_decide_eq_true h2
                                      have hlt := hPnum2 v hmem
                                      omega
                              | false => rfl
                            exact vars_from_neg _ wsa v hraw hra
                          obtain ⟨hbout, hrout⟩ :=
                            (unify_preserves_absent f).1 wtf _ wsa fs2 htri2 hu v hain hbin hba hra
                          refine ⟨?_, hrout, hbout⟩
                          cases hocc3 : occurs_in v (Tyx.tvar wca) with
                          | true =>
                              exfalso
                              simp only [occurs_in] at hocc3
                              have hvca : v = wca := of_decide_eq_true hocc3
                              have hlt := hPnum2 v hmem
                              omega
                          | false => rfl
  | elet x bound bbody ihb ihb2 =>
      simp only [w_infer] at h
      cases hrecb : w_infer e bound s c f with
      | none =>
          rw [hrecb] at h
          nomatch h
      | some wrv =>
          rw [hrecb] at h
          cases wrv with
          | mk_wresult wtv wsv wcv =>
              simp only [] at h
              have htri1 : triangular wsv :=
                w_infer_triangular _ _ _ _ _ _ _ _ htri hrecb
              obtain ⟨hleb, hwtvb, hwsvb⟩ :=
                w_infer_below e bound s c f wtv wsv wcv he hs hrecb
              have hPnum1 : ∀ v, mem_int v P = true → v < wcv :=
                fun v hv => by have := hPnum v hv; omega
              have hih1 := ihb _ _ _ _ _ _ _ htri hs he hPnum hPsubst hPenv hrecb
              have hPsubst1 : ∀ v, mem_int v P = true →
                  bound_in v wsv = false ∧ subst_refs v wsv = false :=
                fun v hv => ⟨(hih1 v hv).2.2, (hih1 v hv).2.1⟩
              have hPenv2 : ∀ v, mem_int v P = true →
                  mem_int v (env_free_vars (Env.econs x
                    (generalize (env_free_vars (env_resolve e wsv)) (resolve wtv wsv)) e)) = false := by
                intro v hmem
                simp only [env_free_vars, mem_append_int, Bool.or_eq_false_iff]
                refine ⟨?_, hPenv v hmem⟩
                cases hsf : mem_int v (scheme_free_vars
                    (generalize (env_free_vars (env_resolve e wsv)) (resolve wtv wsv))) with
                | true =>
                    exfalso
                    have hf : mem_int v (free_vars (resolve wtv wsv)) = true := by
                      have h2 := (mem_scheme_free_vars v _ (resolve wtv wsv)).mp hsf
                      exact h2.1
                    have hocc := occurs_of_mem_free_vars _ v hf
                    have hf2 := vars_from wtv wsv v hocc
                    obtain ⟨ho1, hr1, _⟩ := hih1 v hmem
                    cases hf2 with
                    | inl ho =>
                        rw [ho] at ho1
                        nomatch ho1
                    | inr hr =>
                        rw [hr] at hr1
                        nomatch hr1
                | false => rfl
              have he2 : env_below wcv (Env.econs x
                  (generalize (env_free_vars (env_resolve e wsv)) (resolve wtv wsv)) e) :=
                ⟨below_resolve wcv wtv wsv hwtvb hwsvb,
                 env_below_mono c wcv e he hleb⟩
              intro v hmem
              exact ihb2 _ _ _ _ _ _ _ htri1 hwsvb he2 hPnum1 hPsubst1 hPenv2 h v hmem


/-- resolution outputs a bare variable only for variable inputs -/
theorem resolve_bare_tvar (t : Tyx) (s : Subst) (gv : Int)
    (h : resolve t s = Tyx.tvar gv) : ∃ x, t = Tyx.tvar x := by
  cases t with
  | tint => simp only [resolve] at h; nomatch h
  | tbool => simp only [resolve] at h; nomatch h
  | tstr => simp only [resolve] at h; nomatch h
  | tunit => simp only [resolve] at h; nomatch h
  | tvar x => exact ⟨x, rfl⟩
  | tlist e => simp only [resolve] at h; nomatch h
  | ttuple es => simp only [resolve] at h; nomatch h
  | tfun a r => simp only [resolve] at h; nomatch h
  | tcon n xs => simp only [resolve] at h; nomatch h



/-- chain-image survival: if x occurs in t and x chains to gv, then gv
    occurs in the resolution of t -/
theorem occurs_chain_image (x gv : Int) (t : Tyx) (s : Subst) :
    occurs_in x t = true →
    resolve (Tyx.tvar x) s = Tyx.tvar gv →
    occurs_in gv (resolve t s) = true := by
  refine resolve.induct
    (motive1 := fun ts s' => occurs_in_list x ts = true →
      resolve (Tyx.tvar x) s' = Tyx.tvar gv →
      occurs_in_list gv (resolve_list ts s') = true)
    (motive2 := fun t2 s' => occurs_in x t2 = true →
      resolve (Tyx.tvar x) s' = Tyx.tvar gv →
      occurs_in gv (resolve t2 s') = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t s
  · intro s' hocc hchain
    simp only [occurs_in_list] at hocc
    nomatch hocc
  · intro s' h2 t2 ih2 ih1 hocc hchain
    simp only [occurs_in_list, Bool.or_eq_true_iff] at hocc
    simp only [resolve_list, occurs_in_list, Bool.or_eq_true_iff]
    cases hocc with
    | inl hh =>
        left
        exact ih2 hh hchain
    | inr ht =>
        right
        exact ih1 ht hchain
  · intro x' hocc hchain
    have hxeq : x = x' := of_decide_eq_true hocc
    rw [hxeq] at hchain
    rw [hchain]
    exact decide_eq_true rfl
  · intro x' sid sty stail hdec ih hocc hchain
    have hxeq : x = x' := of_decide_eq_true hocc
    rw [hxeq] at hchain
    simp only [resolve] at hchain
    rw [hdec] at hchain
    simp only [resolve]
    rw [hdec, hchain]
    exact decide_eq_true rfl
  · intro x' sid sty stail hdec ih hocc hchain
    have hxeq : x = x' := of_decide_eq_true hocc
    rw [hxeq] at hchain
    simp only [resolve] at hchain
    have hd : decide (x' = sid) = false := by
      cases h2 : decide (x' = sid) <;> simp_all
    rw [hd] at hchain
    simp only [resolve]
    rw [hd, hchain]
    exact decide_eq_true rfl
  · intro s' e ih hocc hchain
    simp only [occurs_in] at hocc
    simp only [resolve, occurs_in]
    exact ih hocc hchain
  · intro s' es ih hocc hchain
    simp only [occurs_in] at hocc
    simp only [resolve, occurs_in]
    exact ih hocc hchain
  · intro s' args ret iha ihr hocc hchain
    simp only [occurs_in, Bool.or_eq_true_iff] at hocc
    simp only [resolve, occurs_in, Bool.or_eq_true_iff]
    cases hocc with
    | inl h1 =>
        left
        exact iha h1 hchain
    | inr h2 =>
        right
        exact ihr h2 hchain
  · intro s' n xs ih hocc hchain
    simp only [occurs_in] at hocc
    simp only [resolve, occurs_in]
    exact ih hocc hchain
  · intro t2 s' hvar hlist htuple hfun hcon hocc hchain
    cases t2 with
    | tint => simp only [occurs_in] at hocc; nomatch hocc
    | tbool => simp only [occurs_in] at hocc; nomatch hocc
    | tstr => simp only [occurs_in] at hocc; nomatch hocc
    | tunit => simp only [occurs_in] at hocc; nomatch hocc
    | tvar x2 => exact absurd rfl (hvar x2)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)


/-- embedded exposure transport: if x occurs in t and resolution of x
    exposes gv anywhere (embedded or bare), then resolution of t exposes gv.
    strictly more general than occurs_chain_image — the scan cases are trivial
    because the goal IS the hypothesis for variable types. -/
theorem occurs_resolve_embed (x gv : Int) (t : Tyx) (s : Subst) :
    occurs_in x t = true →
    occurs_in gv (resolve (Tyx.tvar x) s) = true →
    occurs_in gv (resolve t s) = true := by
  refine resolve.induct
    (motive1 := fun ts s' => occurs_in_list x ts = true →
      occurs_in gv (resolve (Tyx.tvar x) s') = true →
      occurs_in_list gv (resolve_list ts s') = true)
    (motive2 := fun t2 s' => occurs_in x t2 = true →
      occurs_in gv (resolve (Tyx.tvar x) s') = true →
      occurs_in gv (resolve t2 s') = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t s
  · intro s' hocc hexp
    simp only [occurs_in_list] at hocc
    nomatch hocc
  · intro s' h2 t2 ih2 ih1 hocc hexp
    simp only [occurs_in_list, Bool.or_eq_true_iff] at hocc
    simp only [resolve_list, occurs_in_list, Bool.or_eq_true_iff]
    cases hocc with
    | inl hh =>
        left
        exact ih2 hh hexp
    | inr ht =>
        right
        exact ih1 ht hexp
  · intro x' hocc hexp
    have hxeq : x = x' := of_decide_eq_true hocc
    rw [hxeq] at hexp
    exact hexp
  · intro x' sid sty stail hdec ih hocc hexp
    have hxeq : x = x' := of_decide_eq_true hocc
    rw [hxeq] at hexp
    exact hexp
  · intro x' sid sty stail hdec ih hocc hexp
    have hxeq : x = x' := of_decide_eq_true hocc
    rw [hxeq] at hexp
    exact hexp
  · intro s' e ih hocc hexp
    simp only [occurs_in] at hocc
    simp only [resolve, occurs_in]
    exact ih hocc hexp
  · intro s' es ih hocc hexp
    simp only [occurs_in] at hocc
    simp only [resolve, occurs_in]
    exact ih hocc hexp
  · intro s' args ret iha ihr hocc hexp
    simp only [occurs_in, Bool.or_eq_true_iff] at hocc
    simp only [resolve, occurs_in, Bool.or_eq_true_iff]
    cases hocc with
    | inl h1 =>
        left
        exact iha h1 hexp
    | inr h2 =>
        right
        exact ihr h2 hexp
  · intro s' n xs ih hocc hexp
    simp only [occurs_in] at hocc
    simp only [resolve, occurs_in]
    exact ih hocc hexp
  · intro t2 s' hvar hlist htuple hfun hcon hocc hexp
    cases t2 with
    | tint => simp only [occurs_in] at hocc; nomatch hocc
    | tbool => simp only [occurs_in] at hocc; nomatch hocc
    | tstr => simp only [occurs_in] at hocc; nomatch hocc
    | tunit => simp only [occurs_in] at hocc; nomatch hocc
    | tvar x2 => exact absurd rfl (hvar x2)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)


/-- quantified-variable absence over an environment -/
def env_quant_absent (gv : Int) : Env → Prop
  | Env.enil => True
  | Env.econs _ (Scheme.mk_scheme svars _) etail =>
      mem_int gv svars = false ∧ env_quant_absent gv etail

/-- scheme-level chain exposure: if x is scheme-free and chains to gv,
    then gv is scheme-free in the resolved scheme -/
theorem scheme_chain_expose (x gv : Int) (svars : List Int) (body : Tyx) (s : Subst)
    (hfree : mem_int x (scheme_free_vars (Scheme.mk_scheme svars body)) = true)
    (hchain : resolve (Tyx.tvar x) s = Tyx.tvar gv)
    (hgv : mem_int gv svars = false) :
    mem_int gv (scheme_free_vars (Scheme.mk_scheme svars (resolve body s))) = true := by
  have hf := (mem_scheme_free_vars x svars body).mp hfree
  have hocc : occurs_in x body = true := occurs_of_mem_free_vars body x hf.1
  have himg : occurs_in gv (resolve body s) = true :=
    occurs_chain_image x gv body s hocc hchain
  have hmem : mem_int gv (free_vars (resolve body s)) = true :=
    mem_free_vars_of_occurs (resolve body s) gv himg
  exact (mem_scheme_free_vars gv svars (resolve body s)).mpr ⟨hmem, hgv⟩

/-- the crux of HM correctness: if an env-free variable chains to gv,
    then gv is free in the resolved environment — so generalize, which
    excludes exactly those, never quantifies a chained-to variable -/
theorem env_chain_expose (x gv : Int) (e : Env) (s : Subst)
    (hfree : mem_int x (env_free_vars e) = true)
    (hchain : resolve (Tyx.tvar x) s = Tyx.tvar gv)
    (hgv : env_quant_absent gv e) :
    mem_int gv (env_free_vars (env_resolve e s)) = true := by
  induction e with
  | enil =>
      simp only [env_free_vars, mem_int] at hfree
      nomatch hfree
  | econs ex sch etail ih =>
      cases sch with
      | mk_scheme svars body =>
          rw [mem_env_free_vars_cons] at hfree
          simp only [Bool.or_eq_true_iff] at hfree
          simp only [env_quant_absent] at hgv
          simp only [env_resolve, env_free_vars, mem_append_int, Bool.or_eq_true_iff]
          cases hfree with
          | inl hh =>
              left
              exact scheme_chain_expose x gv svars body s hh hchain hgv.1
          | inr ht =>
              right
              exact ih ht hgv.2




/-- scheme-level embedded exposure: if x is scheme-free and resolution of x
    exposes gv anywhere, then gv is scheme-free in the resolved scheme.
    this is the strong form covering embedded (not just bare-chain) exposure. -/
theorem scheme_embed_expose (x gv : Int) (svars : List Int) (body : Tyx) (s : Subst)
    (hfree : mem_int x (scheme_free_vars (Scheme.mk_scheme svars body)) = true)
    (hexp : occurs_in gv (resolve (Tyx.tvar x) s) = true)
    (hgv : mem_int gv svars = false) :
    mem_int gv (scheme_free_vars (Scheme.mk_scheme svars (resolve body s))) = true := by
  have hf := (mem_scheme_free_vars x svars body).mp hfree
  have hocc : occurs_in x body = true := occurs_of_mem_free_vars body x hf.1
  have himg : occurs_in gv (resolve body s) = true :=
    occurs_resolve_embed x gv body s hocc hexp
  have hmem : mem_int gv (free_vars (resolve body s)) = true :=
    mem_free_vars_of_occurs (resolve body s) gv himg
  exact (mem_scheme_free_vars gv svars (resolve body s)).mpr ⟨hmem, hgv⟩

/-- embedded-exposure form of the HM crux: if an env-free variable's
    resolution exposes gv anywhere (embedded or bare), then gv is free in
    the resolved environment — so generalize never quantifies any variable
    exposed through env-free variables, in any position. -/
theorem env_embed_expose (x gv : Int) (e : Env) (s : Subst)
    (hfree : mem_int x (env_free_vars e) = true)
    (hexp : occurs_in gv (resolve (Tyx.tvar x) s) = true)
    (hgv : env_quant_absent gv e) :
    mem_int gv (env_free_vars (env_resolve e s)) = true := by
  induction e with
  | enil =>
      simp only [env_free_vars, mem_int] at hfree
      nomatch hfree
  | econs ex sch etail ih =>
      cases sch with
      | mk_scheme svars body =>
          rw [mem_env_free_vars_cons] at hfree
          simp only [Bool.or_eq_true_iff] at hfree
          simp only [env_quant_absent] at hgv
          simp only [env_resolve, env_free_vars, mem_append_int, Bool.or_eq_true_iff]
          cases hfree with
          | inl hh =>
              left
              exact scheme_embed_expose x gv svars body s hh hexp hgv.1
          | inr ht =>
              right
              exact ih ht hgv.2


/-- singleton resolution is trivial on types not mentioning the key -/
theorem resolve_singleton_no_occur (x : Int) (v : Tyx) (t : Tyx)
    (hocc : occurs_in x t = false) :
    resolve t (Subst.scons x v Subst.snil) = t := by
  refine free_vars.induct
    (motive_1 := fun ts => occurs_in_list x ts = false →
      resolve_list ts (Subst.scons x v Subst.snil) = ts)
    (motive_2 := fun t2 => occurs_in x t2 = false →
      resolve t2 (Subst.scons x v Subst.snil) = t2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hocc
  · intro id hocc2
    simp only [occurs_in] at hocc2
    simp only [resolve]
    cases h2 : decide (id = x) with
    | true =>
        exfalso
        simp_all
    | false =>
        rfl
  · intro e ih hocc2
    simp only [occurs_in] at hocc2
    simp only [resolve]
    rw [ih hocc2]
  · intro es ih hocc2
    simp only [occurs_in] at hocc2
    simp only [resolve]
    rw [ih hocc2]
  · intro args ret ih1 ih2 hocc2
    simp only [occurs_in, Bool.or_eq_false_iff] at hocc2
    simp only [resolve]
    rw [ih1 hocc2.1, ih2 hocc2.2]
  · intro n xs ih hocc2
    simp only [occurs_in] at hocc2
    simp only [resolve]
    rw [ih hocc2]
  · intro t2 hvar hlist htuple hfun hcon hocc2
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
  · intro hocc2
    simp only [resolve_list]
  · intro h2 t2 ih2 ih1 hocc2
    simp only [occurs_in_list, Bool.or_eq_false_iff] at hocc2
    simp only [resolve_list]
    rw [ih2 hocc2.1, ih1 hocc2.2]


/-- chain characterization through bottom insertion: a bare-gv chain in the
    extended substitution either pre-existed or the new binding is itself
    bare-gv-valued — the closure step of the master invariant -/
theorem chain_insert_bottom (u x gv : Int) (ty : Tyx) (s : Subst)
    (h : resolve (Tyx.tvar u) (insert_bottom x ty s) = Tyx.tvar gv) :
    resolve (Tyx.tvar u) s = Tyx.tvar gv ∨ ty = Tyx.tvar gv := by
  rw [resolve_compose] at h
  obtain ⟨w, hw⟩ := resolve_bare_tvar _ _ _ h
  rw [hw] at h
  cases hwx : decide (w = x) with
  | true =>
      right
      simp only [resolve] at h
      rw [hwx] at h
      rw [show (if true = true then resolve ty Subst.snil else Tyx.tvar w) = resolve ty Subst.snil from rfl] at h
      rw [resolve_sn] at h
      exact h
  | false =>
      left
      simp only [resolve] at h
      rw [hwx] at h
      rw [show (if false = true then resolve ty Subst.snil else Tyx.tvar w) = Tyx.tvar w from rfl] at h
      injection h with hwgv
      subst hwgv
      exact hw


/-- exposure analysis for singleton resolution: gv exposed after substituting
    x := ty either pre-existed in t, or came in through an occurrence of x
    with gv present in ty. -/
theorem occurs_singleton_analysis (gv x : Int) (ty t : Tyx) :
    occurs_in gv (resolve t (Subst.scons x ty Subst.snil)) = true →
    occurs_in gv t = true ∨ (occurs_in x t = true ∧ occurs_in gv ty = true) := by
  refine free_vars.induct
    (motive_1 := fun ts =>
      occurs_in_list gv (resolve_list ts (Subst.scons x ty Subst.snil)) = true →
      occurs_in_list gv ts = true ∨ (occurs_in_list x ts = true ∧ occurs_in gv ty = true))
    (motive_2 := fun t2 =>
      occurs_in gv (resolve t2 (Subst.scons x ty Subst.snil)) = true →
      occurs_in gv t2 = true ∨ (occurs_in x t2 = true ∧ occurs_in gv ty = true))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro id h
    simp only [resolve] at h
    cases hx : decide (id = x) with
    | true =>
        rw [hx] at h
        rw [show (if true = true then resolve ty Subst.snil else Tyx.tvar id) = resolve ty Subst.snil from rfl] at h
        rw [resolve_sn] at h
        right
        have hidx : id = x := of_decide_eq_true hx
        exact ⟨decide_eq_true hidx.symm, h⟩
    | false =>
        rw [hx] at h
        rw [show (if false = true then resolve ty Subst.snil else Tyx.tvar id) = Tyx.tvar id from rfl] at h
        simp only [occurs_in] at h
        left
        simp only [occurs_in]
        exact h
  · intro e ih h
    simp only [resolve, occurs_in] at h
    simp only [occurs_in]
    exact ih h
  · intro es ih h
    simp only [resolve, occurs_in] at h
    simp only [occurs_in]
    exact ih h
  · intro args ret ih1 ih2 h
    simp only [resolve, occurs_in, Bool.or_eq_true_iff] at h
    simp only [occurs_in, Bool.or_eq_true_iff]
    cases h with
    | inl hh =>
        cases ih1 hh with
        | inl h2 => exact Or.inl (Or.inl h2)
        | inr h2 => exact Or.inr ⟨Or.inl h2.1, h2.2⟩
    | inr hh =>
        cases ih2 hh with
        | inl h2 => exact Or.inl (Or.inr h2)
        | inr h2 => exact Or.inr ⟨Or.inr h2.1, h2.2⟩
  · intro n xs ih h
    simp only [resolve, occurs_in] at h
    simp only [occurs_in]
    exact ih h
  · intro t2 hvar hlist htuple hfun hcon h
    cases t2 with
    | tint => simp only [resolve, occurs_in] at h; nomatch h
    | tbool => simp only [resolve, occurs_in] at h; nomatch h
    | tstr => simp only [resolve, occurs_in] at h; nomatch h
    | tunit => simp only [resolve, occurs_in] at h; nomatch h
    | tvar x2 => exact absurd rfl (hvar x2)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)
  · intro h
    simp only [resolve_list, occurs_in_list] at h
    nomatch h
  · intro h2 t2 ih2 ih1 h
    simp only [resolve_list, occurs_in_list, Bool.or_eq_true_iff] at h
    simp only [occurs_in_list, Bool.or_eq_true_iff]
    cases h with
    | inl hh =>
        cases ih2 hh with
        | inl h3 => exact Or.inl (Or.inl h3)
        | inr h3 => exact Or.inr ⟨Or.inl h3.1, h3.2⟩
    | inr hh =>
        cases ih1 hh with
        | inl h3 => exact Or.inl (Or.inr h3)
        | inr h3 => exact Or.inr ⟨Or.inr h3.1, h3.2⟩

/-- no new exposure through bottom-insert: if ty is gv-free and u was not
    exposed before, u stays unexposed after inserting x ↦ ty at the bottom. -/
theorem insert_bottom_no_new_exposure (u x gv : Int) (ty : Tyx) (s : Subst)
    (hty : occurs_in gv ty = false)
    (hpre : occurs_in gv (resolve (Tyx.tvar u) s) = false) :
    occurs_in gv (resolve (Tyx.tvar u) (insert_bottom x ty s)) = false := by
  rw [resolve_compose]
  cases hpost : occurs_in gv (resolve (resolve (Tyx.tvar u) s) (Subst.scons x ty Subst.snil)) with
  | true =>
      exfalso
      have ana := occurs_singleton_analysis gv x ty (resolve (Tyx.tvar u) s) hpost
      cases ana with
      | inl hpre2 =>
          rw [hpre2] at hpre
          nomatch hpre
      | inr hxty =>
          rw [hxty.2] at hty
          nomatch hty
  | false =>
      rfl

/-- exposure source: any gv occurring in a resolution output comes through
    some variable of the input type — resolution is structural substitution,
    so outputs expose only what input variables expose. -/
theorem occurs_resolve_source (t : Tyx) (s : Subst) (gv : Int) :
    occurs_in gv (resolve t s) = true →
    ∃ w, occurs_in w t = true ∧ occurs_in gv (resolve (Tyx.tvar w) s) = true := by
  refine free_vars.induct
    (motive_1 := fun ts =>
      occurs_in_list gv (resolve_list ts s) = true →
      ∃ w, occurs_in_list w ts = true ∧ occurs_in gv (resolve (Tyx.tvar w) s) = true)
    (motive_2 := fun t2 =>
      occurs_in gv (resolve t2 s) = true →
      ∃ w, occurs_in w t2 = true ∧ occurs_in gv (resolve (Tyx.tvar w) s) = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro id h
    exact ⟨id, decide_eq_true rfl, h⟩
  · intro e ih h
    simp only [resolve, occurs_in] at h
    obtain ⟨w, hw1, hw2⟩ := ih h
    exact ⟨w, by simp only [occurs_in]; exact hw1, hw2⟩
  · intro es ih h
    simp only [resolve, occurs_in] at h
    obtain ⟨w, hw1, hw2⟩ := ih h
    exact ⟨w, by simp only [occurs_in]; exact hw1, hw2⟩
  · intro args ret ih1 ih2 h
    simp only [resolve, occurs_in, Bool.or_eq_true_iff] at h
    simp only [occurs_in, Bool.or_eq_true_iff]
    cases h with
    | inl hh =>
        obtain ⟨w, hw1, hw2⟩ := ih1 hh
        exact ⟨w, Or.inl hw1, hw2⟩
    | inr hh =>
        obtain ⟨w, hw1, hw2⟩ := ih2 hh
        exact ⟨w, Or.inr hw1, hw2⟩
  · intro n xs ih h
    simp only [resolve, occurs_in] at h
    obtain ⟨w, hw1, hw2⟩ := ih h
    exact ⟨w, by simp only [occurs_in]; exact hw1, hw2⟩
  · intro t2 hvar hlist htuple hfun hcon h
    cases t2 with
    | tint => simp only [resolve, occurs_in] at h; nomatch h
    | tbool => simp only [resolve, occurs_in] at h; nomatch h
    | tstr => simp only [resolve, occurs_in] at h; nomatch h
    | tunit => simp only [resolve, occurs_in] at h; nomatch h
    | tvar x2 => exact absurd rfl (hvar x2)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)
  · intro h
    simp only [resolve_list, occurs_in_list] at h
    nomatch h
  · intro h2 t2 ih2 ih1 h
    simp only [resolve_list, occurs_in_list, Bool.or_eq_true_iff] at h
    simp only [occurs_in_list, Bool.or_eq_true_iff]
    cases h with
    | inl hh =>
        obtain ⟨w, hw1, hw2⟩ := ih2 hh
        exact ⟨w, Or.inl hw1, hw2⟩
    | inr hh =>
        obtain ⟨w, hw1, hw2⟩ := ih1 hh
        exact ⟨w, Or.inr hw1, hw2⟩

/-- variables appearing in a resolved output inherit non-exposure: if every
    variable of t is gv-exposure-free in s (triangular), then every variable
    of the output is too.  output variables are unbound, so their resolution
    is themselves — exposure would mean they ARE gv, contradicting the input
    cleanliness through the source lemma. -/
theorem resolve_output_var_no_exposure (t : Tyx) (s : Subst) (htri : triangular s) (z gv : Int)
    (hz : occurs_in z (resolve t s) = true)
    (hclean : ∀ w, occurs_in w t = true → occurs_in gv (resolve (Tyx.tvar w) s) = false) :
    occurs_in gv (resolve (Tyx.tvar z) s) = false := by
  have hub : bound_in z s = false := output_vars_unbound t s htri z hz
  have hself : resolve (Tyx.tvar z) s = Tyx.tvar z := resolve_unbound_self z s hub
  cases hexp : occurs_in gv (resolve (Tyx.tvar z) s) with
  | true =>
      exfalso
      rw [hself] at hexp
      simp only [occurs_in] at hexp
      have hzgv : z = gv := (of_decide_eq_true hexp).symm
      rw [hzgv] at hz
      obtain ⟨w, hw1, hw2⟩ := occurs_resolve_source t s gv hz
      rw [hclean w hw1] at hw2
      nomatch hw2
  | false =>
      rfl

/-- THE UNIFY-LEVEL EXPOSURE PRESERVATION — the main peak of the chain
    invariant layer.  if no variable of the inputs exposes gv, unification
    creates no new exposure: every previously non-exposing variable stays
    non-exposing.  the bind case is closed by insert_bottom_no_new_exposure
    with occurs_resolve_source supplying the bound type's gv-freedom; the
    structural cases thread non-exposure through the inheritance lemma
    (resolve_output_var_no_exposure) and the induction hypotheses themselves
    for the extended substitutions. -/
theorem unify_preserves_no_exposure (f : Fuel) (gv : Int) :
    (∀ a b s s', triangular s → unify a b s f = some s' →
      (∀ w, occurs_in w a = true → occurs_in gv (resolve (Tyx.tvar w) s) = false) →
      (∀ w, occurs_in w b = true → occurs_in gv (resolve (Tyx.tvar w) s) = false) →
      ∀ u, occurs_in gv (resolve (Tyx.tvar u) s) = false →
        occurs_in gv (resolve (Tyx.tvar u) s') = false) ∧
    (∀ xs ys s s', triangular s → unify_pair_list xs ys s f = some s' →
      (∀ w, occurs_in_list w xs = true → occurs_in gv (resolve (Tyx.tvar w) s) = false) →
      (∀ w, occurs_in_list w ys = true → occurs_in gv (resolve (Tyx.tvar w) s) = false) →
      ∀ u, occurs_in gv (resolve (Tyx.tvar u) s) = false →
        occurs_in gv (resolve (Tyx.tvar u) s') = false) := by
  induction f with
  | fz =>
      constructor
      · intro a b s s' htri h ha hb u hu
        simp only [unify] at h
        nomatch h
      · intro xs ys s s' htri h ha hb u hu
        simp only [unify_pair_list] at h
        nomatch h
  | fs fp ih =>
      obtain ⟨ihu, ihp⟩ := ih
      constructor
      · intro a b s s' htri h ha hb u hu
        simp only [unify] at h
        split at h
        · rename_i heq
          injection h with hs
          subst hs
          exact hu
        · split at h
          · rename_i x bt hra
            split at h
            · nomatch h
            · rename_i hocc
              injection h with hs
              subst hs
              have htyclean : occurs_in gv (resolve b s) = false := by
                cases hg : occurs_in gv (resolve b s) with
                | true =>
                    exfalso
                    obtain ⟨w, hw1, hw2⟩ := occurs_resolve_source b s gv hg
                    rw [hb w hw1] at hw2
                    nomatch hw2
                | false => rfl
              exact insert_bottom_no_new_exposure u bt gv (resolve b s) s htyclean hu
          · rename_i hnotvar
            split at h
            · rename_i x bt hrb
              split at h
              · nomatch h
              · rename_i hocc
                injection h with hs
                subst hs
                have htyclean : occurs_in gv (resolve a s) = false := by
                  cases hg : occurs_in gv (resolve a s) with
                  | true =>
                      exfalso
                      obtain ⟨w, hw1, hw2⟩ := occurs_resolve_source a s gv hg
                      rw [ha w hw1] at hw2
                      nomatch hw2
                  | false => rfl
                exact insert_bottom_no_new_exposure u bt gv (resolve a s) s htyclean hu
            · split at h
              · rename_i ea hra
                split at h
                · rename_i eb hrb
                  have hca : ∀ w, occurs_in w ea = true → occurs_in gv (resolve (Tyx.tvar w) s) = false := by
                    intro w hw
                    have hwra : occurs_in w (resolve a s) = true := by
                      rw [hra]
                      simp only [occurs_in]
                      exact hw
                    exact resolve_output_var_no_exposure a s htri w gv hwra ha
                  have hcb : ∀ w, occurs_in w eb = true → occurs_in gv (resolve (Tyx.tvar w) s) = false := by
                    intro w hw
                    have hwrb : occurs_in w (resolve b s) = true := by
                      rw [hrb]
                      simp only [occurs_in]
                      exact hw
                    exact resolve_output_var_no_exposure b s htri w gv hwrb hb
                  exact ihu ea eb s s' htri h hca hcb u hu
                · nomatch h
              · rename_i xa hra
                split at h
                · rename_i xb hrb
                  have hca : ∀ w, occurs_in_list w xa = true → occurs_in gv (resolve (Tyx.tvar w) s) = false := by
                    intro w hw
                    have hwra : occurs_in w (resolve a s) = true := by
                      rw [hra]
                      simp only [occurs_in]
                      exact hw
                    exact resolve_output_var_no_exposure a s htri w gv hwra ha
                  have hcb : ∀ w, occurs_in_list w xb = true → occurs_in gv (resolve (Tyx.tvar w) s) = false := by
                    intro w hw
                    have hwrb : occurs_in w (resolve b s) = true := by
                      rw [hrb]
                      simp only [occurs_in]
                      exact hw
                    exact resolve_output_var_no_exposure b s htri w gv hwrb hb
                  exact ihp xa xb s s' htri h hca hcb u hu
                · nomatch h
              · rename_i aa ra2 hra
                split at h
                · rename_i ab rb2 hrb
                  split at h
                  · rename_i ov hpair
                    have hcaa : ∀ w, occurs_in_list w aa = true → occurs_in gv (resolve (Tyx.tvar w) s) = false := by
                      intro w hw
                      have hwra : occurs_in w (resolve a s) = true := by
                        rw [hra]
                        simp only [occurs_in, Bool.or_eq_true_iff]
                        exact Or.inl hw
                      exact resolve_output_var_no_exposure a s htri w gv hwra ha
                    have hcab : ∀ w, occurs_in_list w ab = true → occurs_in gv (resolve (Tyx.tvar w) s) = false := by
                      intro w hw
                      have hwrb : occurs_in w (resolve b s) = true := by
                        rw [hrb]
                        simp only [occurs_in, Bool.or_eq_true_iff]
                        exact Or.inl hw
                      exact resolve_output_var_no_exposure b s htri w gv hwrb hb
                    have h1 := ihp aa ab s ov htri hpair hcaa hcab
                    have htri_ov : triangular ov := (unify_triangular fp).2 aa ab s ov htri hpair
                    have hcra : ∀ w, occurs_in w ra2 = true → occurs_in gv (resolve (Tyx.tvar w) ov) = false := by
                      intro w hw
                      have hwra : occurs_in w (resolve a s) = true := by
                        rw [hra]
                        simp only [occurs_in, Bool.or_eq_true_iff]
                        exact Or.inr hw
                      have hws : occurs_in gv (resolve (Tyx.tvar w) s) = false :=
                        resolve_output_var_no_exposure a s htri w gv hwra ha
                      exact h1 w hws
                    have hcrb : ∀ w, occurs_in w rb2 = true → occurs_in gv (resolve (Tyx.tvar w) ov) = false := by
                      intro w hw
                      have hwrb : occurs_in w (resolve b s) = true := by
                        rw [hrb]
                        simp only [occurs_in, Bool.or_eq_true_iff]
                        exact Or.inr hw
                      have hws : occurs_in gv (resolve (Tyx.tvar w) s) = false :=
                        resolve_output_var_no_exposure b s htri w gv hwrb hb
                      exact h1 w hws
                    exact ihu ra2 rb2 ov s' htri_ov h hcra hcrb u (h1 u hu)
                  · nomatch h
                · nomatch h
              · rename_i na xa hra
                split at h
                · rename_i nb xb hrb
                  split at h
                  · rename_i hnames
                    have hca : ∀ w, occurs_in_list w xa = true → occurs_in gv (resolve (Tyx.tvar w) s) = false := by
                      intro w hw
                      have hwra : occurs_in w (resolve a s) = true := by
                        rw [hra]
                        simp only [occurs_in]
                        exact hw
                      exact resolve_output_var_no_exposure a s htri w gv hwra ha
                    have hcb : ∀ w, occurs_in_list w xb = true → occurs_in gv (resolve (Tyx.tvar w) s) = false := by
                      intro w hw
                      have hwrb : occurs_in w (resolve b s) = true := by
                        rw [hrb]
                        simp only [occurs_in]
                        exact hw
                      exact resolve_output_var_no_exposure b s htri w gv hwrb hb
                    exact ihp xa xb s s' htri h hca hcb u hu
                  · nomatch h
                · nomatch h
              · nomatch h
      · intro xs ys s s' htri h ha hb u hu
        cases xs with
        | nil =>
            simp only [unify_pair_list] at h
            cases ys with
            | nil =>
                injection h with hs
                subst hs
                exact hu
            | cons y2 yt =>
                nomatch h
        | cons x2 xt =>
            cases ys with
            | nil =>
                simp only [unify_pair_list] at h
                nomatch h
            | cons y2 yt =>
                simp only [unify_pair_list] at h
                split at h
                · rename_i ov hpair
                  have hax : ∀ w, occurs_in w x2 = true → occurs_in gv (resolve (Tyx.tvar w) s) = false := by
                    intro w hw
                    exact ha w (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inl hw)
                  have hby : ∀ w, occurs_in w y2 = true → occurs_in gv (resolve (Tyx.tvar w) s) = false := by
                    intro w hw
                    exact hb w (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inl hw)
                  have h1 := ihu x2 y2 s ov htri hpair hax hby
                  have htri_ov : triangular ov := (unify_triangular fp).1 x2 y2 s ov htri hpair
                  have haxt : ∀ w, occurs_in_list w xt = true → occurs_in gv (resolve (Tyx.tvar w) ov) = false := by
                    intro w hw
                    have hws : occurs_in gv (resolve (Tyx.tvar w) s) = false :=
                      ha w (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inr hw)
                    exact h1 w hws
                  have hbyt : ∀ w, occurs_in_list w yt = true → occurs_in gv (resolve (Tyx.tvar w) ov) = false := by
                    intro w hw
                    have hws : occurs_in gv (resolve (Tyx.tvar w) s) = false :=
                      hb w (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inr hw)
                    exact h1 w hws
                  exact ihp xt yt ov s' htri_ov h haxt hbyt u (h1 u hu)
                · nomatch h

/-- THE REFINED COMMUTATION KERNEL: A2 weakened from range-absence to
    exposure-freedom of NON-KEY input variables.  keys may now sit embedded
    in σ's range — the equation still holds because resolution only exposes
    them through non-key input variables, and exactly those are controlled.
    this is the form the master invariant discharges at application points. -/
theorem resolve_rename_commute_refined (rs σ : Subst) (t : Tyx)
    (ha1 : ∀ k, bound_in k rs = true → bound_in k σ = false)
    (ha2 : ∀ v, occurs_in v t = true → bound_in v rs = false →
      ∀ k, bound_in k rs = true → occurs_in k (resolve (Tyx.tvar v) σ) = false) :
    resolve (rename_apply rs t) σ =
    rename_apply (map_vals (fun ty => resolve ty σ) rs) (resolve t σ) := by
  refine rename_apply.induct rs
    (motive_1 := fun ts => (∀ v, occurs_in_list v ts = true → bound_in v rs = false →
      ∀ k, bound_in k rs = true → occurs_in k (resolve (Tyx.tvar v) σ) = false) →
      resolve_list (rename_apply_list rs ts) σ =
      rename_apply_list (map_vals (fun ty => resolve ty σ) rs) (resolve_list ts σ))
    (motive_2 := fun t => (∀ v, occurs_in v t = true → bound_in v rs = false →
      ∀ k, bound_in k rs = true → occurs_in k (resolve (Tyx.tvar v) σ) = false) →
      resolve (rename_apply rs t) σ =
      rename_apply (map_vals (fun ty => resolve ty σ) rs) (resolve t σ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ha2
  · intro x ov hlook ha2x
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
  · intro x hlook ha2x
    simp only [rename_apply, hlook]
    symm
    apply rename_apply_no_keys
    intro v hv
    rw [map_vals_lookup]
    have hnbx : bound_in x rs = false := lookup_none_not_bound rs x hlook
    cases hkv : bound_in v rs with
    | false =>
        rw [not_bound_lookup_none rs v hkv]
        rfl
    | true =>
        exfalso
        have hxself : occurs_in x (Tyx.tvar x) = true := decide_eq_true rfl
        have hnoexp := ha2x x hxself hnbx v hkv
        rw [hnoexp] at hv
        nomatch hv
  · intro e ih ha2x
    simp only [rename_apply, resolve]
    rw [ih (fun v hv hnb k hk => ha2x v (by simp only [occurs_in]; exact hv) hnb k hk)]
  · intro es ih ha2x
    simp only [rename_apply, resolve]
    rw [ih (fun v hv hnb k hk => ha2x v (by simp only [occurs_in]; exact hv) hnb k hk)]
  · intro args ret iha ihr ha2x
    simp only [rename_apply, resolve]
    rw [iha (fun v hv hnb k hk => ha2x v (by simp only [occurs_in, Bool.or_eq_true_iff]; exact Or.inl hv) hnb k hk),
        ihr (fun v hv hnb k hk => ha2x v (by simp only [occurs_in, Bool.or_eq_true_iff]; exact Or.inr hv) hnb k hk)]
  · intro n xs ih ha2x
    simp only [rename_apply, resolve]
    rw [ih (fun v hv hnb k hk => ha2x v (by simp only [occurs_in]; exact hv) hnb k hk)]
  · intro t2 hvar hlist htuple hfun hcon ha2x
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
  · intro ha2x
    simp only [rename_apply_list, resolve_list]
  · intro h2 t2 ih2 ih1 ha2x
    simp only [rename_apply_list, resolve_list]
    rw [ih2 (fun v hv hnb k hk => ha2x v (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inl hv) hnb k hk),
        ih1 (fun v hv hnb k hk => ha2x v (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inr hv) hnb k hk)]

/-- the refined instantiation corollary: commutation holds when non-quantified
    body variables never expose quantified variables through resolution —
    the exact form the master invariant supplies at application points. -/
theorem instantiate_resolve_commute_refined (svars : List Int) (body : Tyx) (counter : Int)
    (itype : Tyx) (next : Int) (σ : Subst)
    (h : instantiate (Scheme.mk_scheme svars body) counter = Inst_result.mk_inst itype next)
    (ha1 : ∀ k, mem_int k svars = true → bound_in k σ = false)
    (ha2 : ∀ v, occurs_in v body = true → mem_int v svars = false →
      ∀ k, mem_int k svars = true → occurs_in k (resolve (Tyx.tvar v) σ) = false) :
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
      apply resolve_rename_commute_refined
      · intro k hk
        exact ha1 k (build_renaming_keys svars counter k rs next hrec hk)
      · intro v hv hnb k hk
        have hmemk : mem_int k svars = true :=
          build_renaming_keys svars counter k rs next hrec hk
        cases hv2 : mem_int v svars with
        | true =>
            exfalso
            have hbound := build_renaming_binds svars counter v rs next hrec hv2
            rw [hbound] at hnb
            nomatch hnb
        | false =>
            exact ha2 v hv hv2 k hmemk

/-- scheme apartness for the refined commutation: quantified keys are
    unbound in σ, and non-quantified body variables never expose keys
    through resolution.  this is the exact application condition of
    resolve_rename_commute_refined. -/
def scheme_apart (σ : Subst) (svars : List Int) (body : Tyx) : Prop :=
  (∀ k, mem_int k svars = true → bound_in k σ = false) ∧
  (∀ v, occurs_in v body = true → mem_int v svars = false →
    ∀ k, mem_int k svars = true → occurs_in k (resolve (Tyx.tvar v) σ) = false)

/-- apartness-annotated typing judgment: the declarative rules with the
    commutation side conditions embedded at instantiation and
    generalization nodes.  substitution invariance for the full language
    (including let) is proven for annotated derivations; annotations are
    erased in the final statement. -/
inductive HasTypeA (σ : Subst) : Env → Expr → Tyx → Prop where
  | ta_int (e : Env) (n : Int) :
      HasTypeA σ e (Expr.eint n) Tyx.tint
  | ta_var (e : Env) (x : Int) (svars : List Int) (body t : Tyx) :
      env_lookup x e = some (Scheme.mk_scheme svars body) →
      InstOf svars body t →
      scheme_apart σ svars body →
      HasTypeA σ e (Expr.evar x) t
  | ta_lam (e : Env) (x : Int) (body : Expr) (a b : Tyx) :
      HasTypeA σ (Env.econs x (Scheme.mk_scheme [] a) e) body b →
      HasTypeA σ e (Expr.elam x body) (Tyx.tfun [a] b)
  | ta_app (e : Env) (f a : Expr) (ta tb : Tyx) :
      HasTypeA σ e f (Tyx.tfun [ta] tb) →
      HasTypeA σ e a ta →
      HasTypeA σ e (Expr.eapp f a) tb
  | ta_let (e : Env) (x : Int) (v body : Expr) (tv tb : Tyx) (svars : List Int) :
      HasTypeA σ e v tv →
      HasTypeA σ (Env.econs x (Scheme.mk_scheme svars tv) e) body tb →
      scheme_apart σ svars tv →
      HasTypeA σ e (Expr.elet x v body) tb

/-- annotation erasure: annotated derivations are ordinary derivations -/
theorem hasTypeA_erases (σ : Subst) :
    ∀ {e : Env} {ex : Expr} {t : Tyx}, HasTypeA σ e ex t → HasType e ex t := by
  intro e ex t h
  induction h with
  | ta_int e2 n => exact HasType.ty_int e2 n
  | ta_var e2 x svars body t2 hlook hinst _ => exact HasType.ty_var e2 x svars body t2 hlook hinst
  | ta_lam e2 x body a b hh ih => exact HasType.ty_lam e2 x body a b ih
  | ta_app e2 f a ta tb hf ha ihf iha => exact HasType.ty_app e2 f a ta tb ihf iha
  | ta_let e2 x v body tv tb svars hv hb _ ihv ihb =>
      exact HasType.ty_let e2 x v body tv tb svars ihv ihb

/-- apartness of the monomorphic scheme introduced at lambda binders is
    vacuous — there are no quantified keys -/
theorem mono_scheme_apart (σ : Subst) (a : Tyx) : scheme_apart σ [] a := by
  constructor
  · intro k hk
    exact Bool.noConfusion hk
  · intro v hv hv2 k hk
    exact Bool.noConfusion hk

/-- THE STRONG SUBSTITUTION INVARIANCE — full language including let.
    annotation supplies apartness exactly where instantiation needs it;
    the let case re-annotates through the embedded scheme_apart. -/
theorem has_type_subst_strong (σ : Subst) :
    ∀ {e : Env} {ex : Expr} {t : Tyx}, HasTypeA σ e ex t → triangular σ →
    HasType (env_resolve e σ) ex (resolve t σ) := by
  intro e ex t ht
  induction ht with
  | ta_int e2 n =>
      intro htri
      simp only [resolve]
      exact HasType.ty_int _ _
  | ta_var e2 x svars body t2 hlook hinst hapart =>
      intro htri
      obtain ⟨rs, hkeys, hren⟩ := hinst
      have hlook2 := env_lookup_resolve x e2 σ svars body hlook
      have hrw : resolve t2 σ = rename_apply (map_vals (fun ty => resolve ty σ) rs) (resolve body σ) := by
        rw [← hren]
        apply resolve_rename_commute_refined
        · intro k hk
          exact hapart.1 k (hkeys k hk)
        · intro v hv hnb k hk
          cases hvm : mem_int v svars with
          | false =>
              exact hapart.2 v hv hvm k (hkeys k hk)
          | true =>
              have hub : bound_in v σ = false := hapart.1 v hvm
              have hself : resolve (Tyx.tvar v) σ = Tyx.tvar v := resolve_unbound_self v σ hub
              rw [hself]
              simp only [occurs_in]
              cases hkv : decide (k = v) with
              | false => rfl
              | true =>
                  exfalso
                  have hkeqv : k = v := of_decide_eq_true hkv
                  rw [← hkeqv] at hnb
                  rw [hk] at hnb
                  nomatch hnb
      rw [hrw]
      apply HasType.ty_var _ _ svars (resolve body σ) _ hlook2
      exact ⟨map_vals (fun ty => resolve ty σ) rs,
        (fun k hk => hkeys k (by rw [map_vals_bound] at hk; exact hk)), rfl⟩
  | ta_lam e2 x body a b hh ih =>
      intro htri
      simp only [resolve, resolve_list]
      apply HasType.ty_lam
      exact ih htri
  | ta_app e2 f2 a2 ta tb hf ha ihf iha =>
      intro htri
      have hfun : resolve (Tyx.tfun [ta] tb) σ = Tyx.tfun [resolve ta σ] (resolve tb σ) := by
        simp only [resolve, resolve_list]
      have h1 := ihf htri
      rw [hfun] at h1
      exact HasType.ty_app _ _ _ (resolve ta σ) (resolve tb σ) h1 (iha htri)
  | ta_let e2 x v body tv tb svars hv hb hapart ihv ihb =>
      intro htri
      have h2 := ihb htri
      simp only [env_resolve] at h2
      exact HasType.ty_let _ _ _ _ (resolve tv σ) (resolve tb σ) svars (ihv htri) h2

/-- keys never become bound through unification with non-exposing inputs:
    a binding of k requires a bare resolution output tvar k at some leaf,
    and bare outputs are input variables exposing k — contradiction.
    the threading of input cleanliness uses the exposure-preservation
    theorem itself for intermediate extensions. -/
theorem unify_never_binds_clean (f : Fuel) (k : Int) :
    (∀ a b s s', triangular s → unify a b s f = some s' →
      bound_in k s = false →
      (∀ w, occurs_in w a = true → occurs_in k (resolve (Tyx.tvar w) s) = false) →
      (∀ w, occurs_in w b = true → occurs_in k (resolve (Tyx.tvar w) s) = false) →
      bound_in k s' = false) ∧
    (∀ xs ys s s', triangular s → unify_pair_list xs ys s f = some s' →
      bound_in k s = false →
      (∀ w, occurs_in_list w xs = true → occurs_in k (resolve (Tyx.tvar w) s) = false) →
      (∀ w, occurs_in_list w ys = true → occurs_in k (resolve (Tyx.tvar w) s) = false) →
      bound_in k s' = false) := by
  induction f with
  | fz =>
      constructor
      · intro a b s s' htri h hb ha hbb
        simp only [unify] at h
        nomatch h
      · intro xs ys s s' htri h hb ha hbb
        simp only [unify_pair_list] at h
        nomatch h
  | fs fp ih =>
      obtain ⟨ihu, ihp⟩ := ih
      constructor
      · intro a b s s' htri h hb ha hbb
        simp only [unify] at h
        split at h
        · rename_i heq
          injection h with hs
          subst hs
          exact hb
        · split at h
          · rename_i x bt hra
            split at h
            · nomatch h
            · rename_i hocc
              injection h with hs
              subst hs
              rw [bound_in_insert_bottom, Bool.or_eq_false_iff]
              refine ⟨?_, hb⟩
              cases hkb : decide (k = bt) with
              | false =>
                  rfl
              | true =>
                  exfalso
                  have hkv : k = bt := of_decide_eq_true hkb
                  have hexp : occurs_in k (resolve a s) = true := by
                    rw [hra]
                    exact decide_eq_true hkv
                  obtain ⟨w, hw1, hw2⟩ := occurs_resolve_source a s k hexp
                  rw [ha w hw1] at hw2
                  nomatch hw2
          · rename_i hnotvar
            split at h
            · rename_i x bt hrb
              split at h
              · nomatch h
              · rename_i hocc
                injection h with hs
                subst hs
                rw [bound_in_insert_bottom, Bool.or_eq_false_iff]
                refine ⟨?_, hb⟩
                cases hkb : decide (k = bt) with
                | false =>
                    rfl
                | true =>
                    exfalso
                    have hkv : k = bt := of_decide_eq_true hkb
                    have hexp : occurs_in k (resolve b s) = true := by
                      rw [hrb]
                      exact decide_eq_true hkv
                    obtain ⟨w, hw1, hw2⟩ := occurs_resolve_source b s k hexp
                    rw [hbb w hw1] at hw2
                    nomatch hw2
            · split at h
              · rename_i ea hra
                split at h
                · rename_i eb hrb
                  have hca : ∀ w, occurs_in w ea = true → occurs_in k (resolve (Tyx.tvar w) s) = false := by
                    intro w hw
                    have hwra : occurs_in w (resolve a s) = true := by
                      rw [hra]
                      simp only [occurs_in]
                      exact hw
                    exact resolve_output_var_no_exposure a s htri w k hwra ha
                  have hcb : ∀ w, occurs_in w eb = true → occurs_in k (resolve (Tyx.tvar w) s) = false := by
                    intro w hw
                    have hwrb : occurs_in w (resolve b s) = true := by
                      rw [hrb]
                      simp only [occurs_in]
                      exact hw
                    exact resolve_output_var_no_exposure b s htri w k hwrb hbb
                  exact ihu ea eb s s' htri h hb hca hcb
                · nomatch h
              · rename_i xa hra
                split at h
                · rename_i xb hrb
                  have hca : ∀ w, occurs_in_list w xa = true → occurs_in k (resolve (Tyx.tvar w) s) = false := by
                    intro w hw
                    have hwra : occurs_in w (resolve a s) = true := by
                      rw [hra]
                      simp only [occurs_in]
                      exact hw
                    exact resolve_output_var_no_exposure a s htri w k hwra ha
                  have hcb : ∀ w, occurs_in_list w xb = true → occurs_in k (resolve (Tyx.tvar w) s) = false := by
                    intro w hw
                    have hwrb : occurs_in w (resolve b s) = true := by
                      rw [hrb]
                      simp only [occurs_in]
                      exact hw
                    exact resolve_output_var_no_exposure b s htri w k hwrb hbb
                  exact ihp xa xb s s' htri h hb hca hcb
                · nomatch h
              · rename_i aa ra2 hra
                split at h
                · rename_i ab rb2 hrb
                  split at h
                  · rename_i ov hpair
                    have hcaa : ∀ w, occurs_in_list w aa = true → occurs_in k (resolve (Tyx.tvar w) s) = false := by
                      intro w hw
                      have hwra : occurs_in w (resolve a s) = true := by
                        rw [hra]
                        simp only [occurs_in, Bool.or_eq_true_iff]
                        exact Or.inl hw
                      exact resolve_output_var_no_exposure a s htri w k hwra ha
                    have hcab : ∀ w, occurs_in_list w ab = true → occurs_in k (resolve (Tyx.tvar w) s) = false := by
                      intro w hw
                      have hwrb : occurs_in w (resolve b s) = true := by
                        rw [hrb]
                        simp only [occurs_in, Bool.or_eq_true_iff]
                        exact Or.inl hw
                      exact resolve_output_var_no_exposure b s htri w k hwrb hbb
                    have hbo : bound_in k ov = false := ihp aa ab s ov htri hpair hb hcaa hcab
                    have htri_ov : triangular ov := (unify_triangular fp).2 aa ab s ov htri hpair
                    have h1 := (unify_preserves_no_exposure fp k).2 aa ab s ov htri hpair hcaa hcab
                    have hcra : ∀ w, occurs_in w ra2 = true → occurs_in k (resolve (Tyx.tvar w) ov) = false := by
                      intro w hw
                      have hwra : occurs_in w (resolve a s) = true := by
                        rw [hra]
                        simp only [occurs_in, Bool.or_eq_true_iff]
                        exact Or.inr hw
                      have hws : occurs_in k (resolve (Tyx.tvar w) s) = false :=
                        resolve_output_var_no_exposure a s htri w k hwra ha
                      exact h1 w hws
                    have hcrb : ∀ w, occurs_in w rb2 = true → occurs_in k (resolve (Tyx.tvar w) ov) = false := by
                      intro w hw
                      have hwrb : occurs_in w (resolve b s) = true := by
                        rw [hrb]
                        simp only [occurs_in, Bool.or_eq_true_iff]
                        exact Or.inr hw
                      have hws : occurs_in k (resolve (Tyx.tvar w) s) = false :=
                        resolve_output_var_no_exposure b s htri w k hwrb hbb
                      exact h1 w hws
                    exact ihu ra2 rb2 ov s' htri_ov h hbo hcra hcrb
                  · nomatch h
                · nomatch h
              · rename_i na xa hra
                split at h
                · rename_i nb xb hrb
                  split at h
                  · rename_i hnames
                    have hca : ∀ w, occurs_in_list w xa = true → occurs_in k (resolve (Tyx.tvar w) s) = false := by
                      intro w hw
                      have hwra : occurs_in w (resolve a s) = true := by
                        rw [hra]
                        simp only [occurs_in]
                        exact hw
                      exact resolve_output_var_no_exposure a s htri w k hwra ha
                    have hcb : ∀ w, occurs_in_list w xb = true → occurs_in k (resolve (Tyx.tvar w) s) = false := by
                      intro w hw
                      have hwrb : occurs_in w (resolve b s) = true := by
                        rw [hrb]
                        simp only [occurs_in]
                        exact hw
                      exact resolve_output_var_no_exposure b s htri w k hwrb hbb
                    exact ihp xa xb s s' htri h hb hca hcb
                  · nomatch h
                · nomatch h
              · nomatch h
      · intro xs ys s s' htri h hb ha hbb
        cases xs with
        | nil =>
            simp only [unify_pair_list] at h
            cases ys with
            | nil =>
                injection h with hs
                subst hs
                exact hb
            | cons y2 yt =>
                nomatch h
        | cons x2 xt =>
            cases ys with
            | nil =>
                simp only [unify_pair_list] at h
                nomatch h
            | cons y2 yt =>
                simp only [unify_pair_list] at h
                split at h
                · rename_i ov hpair
                  have hax : ∀ w, occurs_in w x2 = true → occurs_in k (resolve (Tyx.tvar w) s) = false := by
                    intro w hw
                    exact ha w (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inl hw)
                  have hby : ∀ w, occurs_in w y2 = true → occurs_in k (resolve (Tyx.tvar w) s) = false := by
                    intro w hw
                    exact hbb w (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inl hw)
                  have hbo : bound_in k ov = false := ihu x2 y2 s ov htri hpair hb hax hby
                  have htri_ov : triangular ov := (unify_triangular fp).1 x2 y2 s ov htri hpair
                  have h1 := (unify_preserves_no_exposure fp k).1 x2 y2 s ov htri hpair hax hby
                  have haxt : ∀ w, occurs_in_list w xt = true → occurs_in k (resolve (Tyx.tvar w) ov) = false := by
                    intro w hw
                    have hws : occurs_in k (resolve (Tyx.tvar w) s) = false :=
                      ha w (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inr hw)
                    exact h1 w hws
                  have hbyt : ∀ w, occurs_in_list w yt = true → occurs_in k (resolve (Tyx.tvar w) ov) = false := by
                    intro w hw
                    have hws : occurs_in k (resolve (Tyx.tvar w) s) = false :=
                      hbb w (by simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inr hw)
                    exact h1 w hws
                  exact ihp xt yt ov s' htri_ov h hbo haxt hbyt
                · nomatch h

/-- variables at or above the counter are unbound in a below-counter
    substitution -/
theorem subst_below_unbound (c : Int) (s : Subst) (v : Int)
    (hs : subst_below c s) (hv : c ≤ v) : bound_in v s = false := by
  induction s with
  | snil => rfl
  | scons sid sty stail ih =>
      simp only [subst_below] at hs
      simp only [bound_in, Bool.or_eq_false_iff]
      refine ⟨?_, ih hs.2.2⟩
      cases hsd : decide (v = sid) with
      | false => rfl
      | true =>
          exfalso
          have hveq : v = sid := of_decide_eq_true hsd
          omega

/-- variables of the monomorphic singleton scheme are exactly the counter -/
theorem mem_mono_tvar_scheme (u c : Int)
    (h : mem_int u (scheme_free_vars (mono_scheme (Tyx.tvar c))) = true) : u = c := by
  have h2 := (mem_scheme_free_vars u [] (Tyx.tvar c)).mp h
  have hfv : mem_int u (free_vars (Tyx.tvar c)) = true := h2.1
  simp only [free_vars, mem_int, Bool.or_false] at hfv
  exact (of_decide_eq_true hfv).symm

/-- fresh variables never expose below-counter keys: they are unbound,
    so their resolution is themselves, and exposure would force k = v,
    contradicting the numeric separation -/
theorem fresh_noexp (v k c : Int) (s : Subst)
    (hs : subst_below c s) (hv : c ≤ v) (hk : k < c) :
    occurs_in k (resolve (Tyx.tvar v) s) = false := by
  have hub : bound_in v s = false := subst_below_unbound c s v hs hv
  have hself : resolve (Tyx.tvar v) s = Tyx.tvar v := resolve_unbound_self v s hub
  rw [hself]
  simp only [occurs_in]
  cases hkv : decide (k = v) with
  | false => rfl
  | true =>
      exfalso
      have h1 : k = v := of_decide_eq_true hkv
      omega

/-- structural quantifier coverage: every env entry's quantified variables
    are protected -/
def env_quant_in_P (P : List Int) : Env → Prop
  | Env.enil => True
  | Env.econs _ (Scheme.mk_scheme svars _) etail =>
      (∀ q, mem_int q svars = true → mem_int q P = true) ∧ env_quant_in_P P etail

/-- protected keys are never free in the resolved environment: resolution
    cannot invent occurrences of them -/
theorem env_P_not_free_in_resolve (P : List Int) (e : Env) (σ : Subst) (k : Int)
    (hkP : mem_int k P = true)
    (hkbound : ∀ k2, mem_int k2 P = true → bound_in k2 σ = false)
    (henvquant : env_quant_in_P P e)
    (henv : ∀ u, mem_int u (env_free_vars e) = true → ∀ k2, mem_int k2 P = true →
      occurs_in k2 (resolve (Tyx.tvar u) σ) = false)
    (hmem : mem_int k (env_free_vars (env_resolve e σ)) = true) : False := by
  induction e with
  | enil =>
      simp only [env_resolve, env_free_vars, mem_int] at hmem
      nomatch hmem
  | econs ex esch etail ih =>
      cases esch with
      | mk_scheme svars body =>
          simp only [env_resolve, mem_env_free_vars_cons, Bool.or_eq_true_iff] at hmem
          simp only [env_quant_in_P] at henvquant
          obtain ⟨hqhead, hqtail⟩ := henvquant
          have henvtail : ∀ u, mem_int u (env_free_vars etail) = true → ∀ k2, mem_int k2 P = true →
              occurs_in k2 (resolve (Tyx.tvar u) σ) = false := by
            intro u hu k2 hk2
            apply henv u _ k2 hk2
            rw [mem_env_free_vars_cons]
            simp only [Bool.or_eq_true_iff]
            exact Or.inr hu
          cases hmem with
          | inl hhead =>
              have hsf := (mem_scheme_free_vars k svars (resolve body σ)).mp hhead
              have hocc : occurs_in k (resolve body σ) = true := occurs_of_mem_free_vars _ _ hsf.1
              obtain ⟨w, hwbody, hwexp⟩ := occurs_resolve_source body σ k hocc
              cases hws : mem_int w svars with
              | true =>
                  have hwP : mem_int w P = true := hqhead w hws
                  have hwunb : bound_in w σ = false := hkbound w hwP
                  have hself : resolve (Tyx.tvar w) σ = Tyx.tvar w := resolve_unbound_self w σ hwunb
                  rw [hself] at hwexp
                  simp only [occurs_in] at hwexp
                  have hkw : k = w := of_decide_eq_true hwexp
                  subst hkw
                  rw [hsf.2] at hws
                  exact Bool.noConfusion hws
              | false =>
                  have hwsf : mem_int w (scheme_free_vars (Scheme.mk_scheme svars body)) = true :=
                    (mem_scheme_free_vars w svars body).mpr ⟨mem_free_vars_of_occurs body w hwbody, hws⟩
                  have hwenv : mem_int w (env_free_vars (Env.econs ex (Scheme.mk_scheme svars body) etail)) = true := by
                    rw [mem_env_free_vars_cons]
                    simp only [Bool.or_eq_true_iff]
                    exact Or.inl hwsf
                  have hcontra := henv w hwenv k hkP
                  rw [hcontra] at hwexp
                  exact Bool.noConfusion hwexp
          | inr htail =>
              exact ih hqtail henvtail htail

/-- quantifier absence from structural coverage: any key outside P is absent
    from every quantifier list in the environment -/
theorem env_quant_absent_of_P (P : List Int) (e : Env) (k : Int)
    (henvquant : env_quant_in_P P e)
    (hk : mem_int k P = false) :
    env_quant_absent k e := by
  induction e with
  | enil => trivial
  | econs ex esch etail ih =>
      cases esch with
      | mk_scheme svars body =>
          simp only [env_quant_in_P] at henvquant
          simp only [env_quant_absent]
          constructor
          · cases hks : mem_int k svars with
            | true =>
                exfalso
                have h1 := henvquant.1 k hks
                rw [h1] at hk
                exact Bool.noConfusion hk
            | false => rfl
          · exact ih henvquant.2

/-- variables non-free in the filter sense: membership in a list filtered
    against env-free variables characterizes exclusion -/
theorem mem_notin_filter_of_notmem (x : Int) (excluded candidates : List Int)
    (hcand : mem_int x candidates = true)
    (hnot : mem_int x (filter_not_in excluded candidates) = false) :
    mem_int x excluded = true := by
  cases hex : mem_int x excluded with
  | true => rfl
  | false =>
      exfalso
      have h1 : mem_int x (filter_not_in excluded candidates) = true :=
        (mem_filter_not_in x excluded candidates).mpr ⟨hcand, hex⟩
      rw [h1] at hnot
      exact Bool.noConfusion hnot

/-- quantifier coverage is monotone in the protected set -/
theorem env_quant_in_P_mono (P P2 : List Int) (e : Env)
    (hsub : ∀ q, mem_int q P = true → mem_int q P2 = true)
    (h : env_quant_in_P P e) : env_quant_in_P P2 e := by
  induction e with
  | enil => trivial
  | econs ex esch etail ih =>
      cases esch with
      | mk_scheme svars body =>
          simp only [env_quant_in_P] at h ⊢
          exact ⟨fun q hq => hsub q (h.1 q hq), ih h.2⟩

/-- If quantified variables are unbound, a free variable of the resolved
    environment comes from a free variable of the original environment. -/
theorem env_resolve_source_free (P : List Int) (e : Env) (s : Subst) (u : Int)
    (hquant : env_quant_in_P P e)
    (hunbound : ∀ k, mem_int k P = true → bound_in k s = false)
    (hfree : mem_int u (env_free_vars (env_resolve e s)) = true) :
    ∃ v, mem_int v (env_free_vars e) = true ∧
      occurs_in u (resolve (Tyx.tvar v) s) = true := by
  induction e with
  | enil => nomatch hfree
  | econs x scheme tail ih =>
      cases scheme with
      | mk_scheme keys body =>
          simp only [env_resolve, mem_env_free_vars_cons, Bool.or_eq_true_iff] at hfree
          simp only [env_quant_in_P] at hquant
          simp only [mem_env_free_vars_cons, Bool.or_eq_true_iff]
          cases hfree with
          | inl hhead =>
              obtain ⟨hbody, hnotkey⟩ := (mem_scheme_free_vars u keys (resolve body s)).mp hhead
              obtain ⟨v, hv, hexposes⟩ :=
                occurs_resolve_source body s u (occurs_of_mem_free_vars _ _ hbody)
              refine ⟨v, Or.inl ?_, hexposes⟩
              apply (mem_scheme_free_vars v keys body).mpr
              refine ⟨mem_free_vars_of_occurs _ _ hv, ?_⟩
              cases hvkey : mem_int v keys with
              | false => rfl
              | true =>
                  have hvunbound := hunbound v (hquant.1 v hvkey)
                  rw [resolve_unbound_self v s hvunbound] at hexposes
                  have huv : u = v := of_decide_eq_true hexposes
                  subst u
                  rw [hvkey] at hnotkey
                  nomatch hnotkey
          | inr htail =>
              obtain ⟨v, hv, hexposes⟩ := ih hquant.2 htail
              exact ⟨v, Or.inr hv, hexposes⟩

/-- A free variable in the resolved environment stays free as long as it is
    unbound in the extended substitution. -/
theorem env_resolve_free_survives (e : Env) (s s' : Subst) (u : Int)
    (hext : Extends s' s) (htri : triangular s) (hunbound : bound_in u s' = false)
    (hfree : mem_int u (env_free_vars (env_resolve e s)) = true) :
    mem_int u (env_free_vars (env_resolve e s')) = true := by
  induction e with
  | enil => nomatch hfree
  | econs x scheme tail ih =>
      cases scheme with
      | mk_scheme keys body =>
          simp only [env_resolve, mem_env_free_vars_cons, Bool.or_eq_true_iff] at hfree ⊢
          cases hfree with
          | inl hhead =>
              obtain ⟨hbody, hnotkey⟩ := (mem_scheme_free_vars u keys (resolve body s)).mp hhead
              have hocc := occurs_resolve_survives (resolve body s) s' u
                (occurs_of_mem_free_vars _ _ hbody) hunbound
              rw [← reresolve body s s' hext htri] at hocc
              exact Or.inl ((mem_scheme_free_vars u keys (resolve body s')).mpr
                ⟨mem_free_vars_of_occurs _ _ hocc, hnotkey⟩)
          | inr htail => exact Or.inr (ih htail)

/-- An inference extension preserves the non-participation of a key when
    it cannot bind the key or introduce new exposures to it. -/
def ResolutionStable (u : Int) (s s' : Subst) : Prop :=
  (bound_in u s = false → bound_in u s' = false) ∧
  (∀ v, occurs_in u (resolve (Tyx.tvar v) s) = false →
    occurs_in u (resolve (Tyx.tvar v) s') = false)

theorem ResolutionStable.refl (u : Int) (s : Subst) : ResolutionStable u s s :=
  ⟨id, fun _ h => h⟩

theorem ResolutionStable.trans {u : Int} {s s' s'' : Subst}
    (h₁ : ResolutionStable u s s') (h₂ : ResolutionStable u s' s'') :
    ResolutionStable u s s'' :=
  ⟨fun h => h₂.1 (h₁.1 h), fun v h => h₂.2 v (h₁.2 v h)⟩

theorem ResolutionStable.type {u : Int} {s s' : Subst}
    (h : ResolutionStable u s s') (t : Tyx)
    (hclean : occurs_in u (resolve t s) = false) :
    occurs_in u (resolve t s') = false := by
  cases hnew : occurs_in u (resolve t s') with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨v, hv, hexposes⟩ := occurs_resolve_source t s' u hnew
      cases hold : occurs_in u (resolve (Tyx.tvar v) s) with
      | false => rw [h.2 v hold] at hexposes; nomatch hexposes
      | true =>
          rw [occurs_resolve_embed v u t s hv hold] at hclean
          nomatch hclean

theorem unify_resolution_stable (u : Int) (a b : Tyx) (s s' : Subst) (f : Fuel)
    (htri : triangular s) (hu : unify a b s f = some s')
    (ha : occurs_in u (resolve a s) = false) (hb : occurs_in u (resolve b s) = false) :
    ResolutionStable u s s' := by
  have hvars (t : Tyx) (ht : occurs_in u (resolve t s) = false) :
      ∀ v, occurs_in v t = true → occurs_in u (resolve (Tyx.tvar v) s) = false := by
    intro v hv
    cases hexposes : occurs_in u (resolve (Tyx.tvar v) s) with
    | false => rfl
    | true => rw [occurs_resolve_embed v u t s hv hexposes] at ht; nomatch ht
  refine ⟨?_, (unify_preserves_no_exposure f u).1 a b s s' htri hu (hvars a ha) (hvars b hb)⟩
  intro hbound
  exact (unify_never_binds_clean f u).1 a b s s' htri hu hbound (hvars a ha) (hvars b hb)

def scheme_exposure_safe (u : Int) (s : Subst) : Scheme → Prop
  | Scheme.mk_scheme keys body =>
    ∀ v, occurs_in v body = true → (v ≠ u ∨ mem_int u keys = false) →
      occurs_in u (resolve (Tyx.tvar v) s) = false

/-- The old key cannot be reached from the environment except through its
    own quantified occurrences, which instantiation always replaces. -/
def env_exposure_safe (u : Int) (s : Subst) : Env → Prop
  | Env.enil => True
  | Env.econs _ sch tail => scheme_exposure_safe u s sch ∧ env_exposure_safe u s tail

theorem env_exposure_safe_of_absent (u : Int) (s : Subst) (e : Env)
    (hq : env_quant_absent u e)
    (hf : mem_int u (env_free_vars (env_resolve e s)) = false) :
    env_exposure_safe u s e := by
  induction e with
  | enil => trivial
  | econs x sch tail ih =>
      cases sch with
      | mk_scheme keys body =>
          simp only [env_resolve, mem_env_free_vars_cons, Bool.or_eq_false_iff] at hf
          refine ⟨?_, ih hq.2 hf.2⟩
          intro v hv _
          cases hexposes : occurs_in u (resolve (Tyx.tvar v) s) with
          | false => rfl
          | true =>
              have hfree := (mem_scheme_free_vars u keys (resolve body s)).mpr
                ⟨mem_free_vars_of_occurs _ _ (occurs_resolve_embed v u body s hv hexposes), hq.1⟩
              rw [hfree] at hf
              nomatch hf.1

theorem env_exposure_safe.not_free {u : Int} {s : Subst} {e : Env}
    (h : env_exposure_safe u s e) : mem_int u (env_free_vars (env_resolve e s)) = false := by
  induction e with
  | enil => rfl
  | econs x sch tail ih =>
      cases sch with
      | mk_scheme keys body =>
          simp only [env_resolve, mem_env_free_vars_cons, Bool.or_eq_false_iff]
          refine ⟨?_, ih h.2⟩
          cases hhead : mem_int u (scheme_free_vars (Scheme.mk_scheme keys (resolve body s))) with
          | false => rfl
          | true =>
              obtain ⟨hbody, hkey⟩ := (mem_scheme_free_vars u keys (resolve body s)).mp hhead
              obtain ⟨v, hv, hexposes⟩ := occurs_resolve_source body s u
                (occurs_of_mem_free_vars _ _ hbody)
              rw [h.1 v hv (Or.inr hkey)] at hexposes
              nomatch hexposes

theorem env_exposure_safe.stable {u : Int} {s s' : Subst} {e : Env}
    (h : env_exposure_safe u s e) (hstable : ResolutionStable u s s') :
    env_exposure_safe u s' e := by
  induction e with
  | enil => trivial
  | econs x sch tail ih =>
      cases sch with
      | mk_scheme keys body =>
          exact ⟨fun v hv hkey => hstable.2 v (h.1 v hv hkey), ih h.2⟩

theorem env_exposure_safe.lookup {u : Int} {s : Subst} {e : Env}
    (h : env_exposure_safe u s e) (x : Int) (sch : Scheme)
    (hlook : env_lookup x e = some sch) : scheme_exposure_safe u s sch := by
  induction e with
  | enil => nomatch hlook
  | econs y head tail ih =>
      simp only [env_lookup] at hlook
      split at hlook
      · injection hlook with heq
        subst sch
        exact h.1
      · exact ih h.2 hlook

theorem scheme_exposure_safe.of_resolve {u : Int} {t : Tyx} {s : Subst}
    (htri : triangular s) (keys : List Int)
    (hkey : occurs_in u (resolve t s) = true → mem_int u keys = true) :
    scheme_exposure_safe u s (Scheme.mk_scheme keys (resolve t s)) := by
  intro v hv hcondition
  have hb := output_vars_unbound t s htri v hv
  rw [resolve_unbound_self v s hb]
  cases heq : occurs_in u (Tyx.tvar v) with
  | false => rfl
  | true =>
      have huv : u = v := of_decide_eq_true heq
      subst v
      cases hcondition with
      | inl hneq => exact absurd rfl hneq
      | inr hnot =>
          rw [hkey hv] at hnot
          nomatch hnot

/-- Inference below an old key's cutoff preserves its lack of exposure,
    including in the resolved result. Its raw result also omits the key
    whenever the input environment omits it. -/
theorem w_infer_resolution_stable (e : Env) (ex : Expr) (s : Subst) (c : Int) (f : Fuel)
    (t : Tyx) (s' : Subst) (c' : Int)
    (htri : triangular s) (hs : subst_below c s) (he : env_below c e)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c')) :
    ∀ u, u < c → env_exposure_safe u s e →
      ResolutionStable u s s' ∧ occurs_in u (resolve t s') = false ∧
      (mem_int u (env_free_vars e) = false → occurs_in u t = false) := by
  induction ex generalizing e s c f t s' c' with
  | eint n =>
      simp only [w_infer] at h
      injection h with hw
      injection hw with ht hsub hc
      subst ht
      subst hsub
      intro u _ _
      exact ⟨ResolutionStable.refl _ _, by simp only [resolve, occurs_in], fun _ => rfl⟩
  | evar x =>
      simp only [w_infer] at h
      cases hlook : env_lookup x e with
      | none => rw [hlook] at h; nomatch h
      | some sch =>
          rw [hlook] at h
          simp only [] at h
          cases sch with
          | mk_scheme keys body =>
              cases hinst : instantiate (Scheme.mk_scheme keys body) c with
              | mk_inst itype next =>
                  rw [hinst] at h
                  injection h with hw
                  injection hw with ht hsub hc
                  subst ht
                  subst hsub
                  intro u huc hsafe
                  have hscheme := hsafe.lookup x _ hlook
                  refine ⟨ResolutionStable.refl _ _, ?_, ?_⟩
                  · cases hout : occurs_in u (resolve itype s) with
                    | false => rfl
                    | true =>
                        obtain ⟨v, hvin, hexposes⟩ := occurs_resolve_source itype s u hout
                        cases instantiate_output_sharp keys body c next itype v hinst hvin with
                        | inl hv =>
                            have hcondition : v ≠ u ∨ mem_int u keys = false := by
                              by_cases hveq : v = u
                              · exact Or.inr (hveq ▸ hv.2)
                              · exact Or.inl hveq
                            rw [hscheme v hv.1 hcondition] at hexposes
                            nomatch hexposes
                        | inr hv =>
                            rw [fresh_noexp v u c s hs (by omega) huc] at hexposes
                            nomatch hexposes
                  · intro hraw
                    cases hout : occurs_in u itype with
                    | false => rfl
                    | true =>
                        cases instantiate_output_sharp keys body c next itype u hinst hout with
                        | inl hu =>
                            have hfree := (mem_scheme_free_vars u keys body).mpr
                              ⟨mem_free_vars_of_occurs _ _ hu.1, hu.2⟩
                            rw [mem_env_free_of_lookup e x _ u hlook hfree] at hraw
                            nomatch hraw
                        | inr hu => omega
  | elam x body ih =>
      simp only [w_infer] at h
      cases hrec : w_infer (Env.econs x (mono_scheme (Tyx.tvar c)) e) body s (c + 1) f with
      | none => rw [hrec] at h; nomatch h
      | some wr =>
          rw [hrec] at h
          cases wr with
          | mk_wresult wt ws wc =>
              injection h with hw
              injection hw with ht hsub hc
              subst ht
              subst hsub
              intro u huc hsafe
              have hcvar : below (c + 1) (Tyx.tvar c) := by
                intro v hv
                have heq : v = c := of_decide_eq_true hv
                omega
              have hext := env_below_cons (c + 1) x (Tyx.tvar c) e hcvar
                (env_below_mono c (c + 1) e he (by omega))
              have hcold := fresh_noexp c u c s hs (by omega) huc
              have hsafe' : env_exposure_safe u s (Env.econs x (mono_scheme (Tyx.tvar c)) e) := by
                refine ⟨?_, hsafe⟩
                intro v hv _
                have heq : v = c := of_decide_eq_true hv
                subst v
                exact hcold
              obtain ⟨hst, hout, hraw⟩ :=
                ih _ _ _ _ _ _ _ htri (subst_below_mono c (c + 1) s hs (by omega)) hext hrec u (by omega) hsafe'
              have htri' := w_infer_triangular _ _ _ _ _ _ _ _ htri hrec
              have hcnew := hst.2 c hcold
              refine ⟨hst, ?_, ?_⟩
              · simp only [resolve, resolve_list, resolve_idem _ _ htri',
                  occurs_in, occurs_in_list, hcnew, hout, Bool.false_or]
              · intro hrawin
                have hrawext : mem_int u (env_free_vars (Env.econs x (mono_scheme (Tyx.tvar c)) e)) = false := by
                  simp only [mem_env_free_vars_cons, Bool.or_eq_false_iff]
                  refine ⟨?_, hrawin⟩
                  rw [mem_scheme_free_mono]
                  have hne : u ≠ c := by omega
                  have hne' : c ≠ u := Ne.symm hne
                  simp [free_vars, mem_int, hne']
                have hout_raw := hraw hrawext
                simp only [occurs_in, occurs_in_list, hcnew, hout_raw, Bool.false_or]
  | eapp ef ea ihf iha =>
      simp only [w_infer] at h
      cases hrecf : w_infer e ef s c f with
      | none => rw [hrecf] at h; nomatch h
      | some wrf =>
          rw [hrecf] at h
          cases wrf with
          | mk_wresult wtf wsf wcf =>
              simp only [] at h
              cases hreca : w_infer e ea wsf wcf f with
              | none => rw [hreca] at h; nomatch h
              | some wra =>
                  rw [hreca] at h
                  cases wra with
                  | mk_wresult wta wsa wca =>
                      simp only [] at h
                      cases hunify : unify wtf (Tyx.tfun [wta] (Tyx.tvar wca)) wsa f with
                      | none => rw [hunify] at h; nomatch h
                      | some fs2 =>
                          rw [hunify] at h
                          injection h with hw
                          injection hw with ht hsub hc
                          subst ht
                          subst hsub
                          intro u huc hsafe
                          obtain ⟨hlef, _, hwsfb⟩ := w_infer_below _ _ _ _ _ _ _ _ he hs hrecf
                          have hef := env_below_mono c wcf e he hlef
                          have htrif := w_infer_triangular _ _ _ _ _ _ _ _ htri hrecf
                          obtain ⟨hlea, _, hwsab⟩ := w_infer_below _ _ _ _ _ _ _ _ hef hwsfb hreca
                          have htria := w_infer_triangular _ _ _ _ _ _ _ _ htrif hreca
                          obtain ⟨hstf, houtf, _⟩ := ihf _ _ _ _ _ _ _ htri hs he hrecf u huc hsafe
                          obtain ⟨hsta, houta, _⟩ := iha _ _ _ _ _ _ _ htrif hwsfb hef hreca u
                            (by omega) (hsafe.stable hstf)
                          have hca := fresh_noexp wca u wca wsa hwsab (by omega) (by omega)
                          have hright : occurs_in u (resolve (Tyx.tfun [wta] (Tyx.tvar wca)) wsa) = false := by
                            simp only [resolve, resolve_list, occurs_in, occurs_in_list, houta, hca, Bool.false_or]
                          have hstu := unify_resolution_stable u wtf _ wsa fs2 f htria hunify
                            (hsta.type wtf houtf) hright
                          refine ⟨hstf.trans (hsta.trans hstu), hstu.2 wca hca, ?_⟩
                          intro _
                          have hne : u ≠ wca := by omega
                          simp [occurs_in, hne]
  | elet x bound body ihv ihb =>
      simp only [w_infer] at h
      cases hrecv : w_infer e bound s c f with
      | none => rw [hrecv] at h; nomatch h
      | some wrv =>
          rw [hrecv] at h
          cases wrv with
          | mk_wresult wtv wsv wcv =>
              intro u huc hsafe
              obtain ⟨hlev, hwtvb, hwsvb⟩ := w_infer_below _ _ _ _ _ _ _ _ he hs hrecv
              have htriv := w_infer_triangular _ _ _ _ _ _ _ _ htri hrecv
              obtain ⟨hstv, houtv, _⟩ := ihv _ _ _ _ _ _ _ htri hs he hrecv u huc hsafe
              let rt := resolve wtv wsv
              let keys := dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars rt))
              have hb : env_below wcv (Env.econs x (Scheme.mk_scheme keys rt) e) :=
                ⟨below_resolve wcv wtv wsv hwtvb hwsvb, env_below_mono c wcv e he hlev⟩
              have hsafe' : env_exposure_safe u wsv (Env.econs x (Scheme.mk_scheme keys rt) e) := by
                refine ⟨scheme_exposure_safe.of_resolve htriv keys ?_, hsafe.stable hstv⟩
                intro hocc
                rw [houtv] at hocc
                nomatch hocc
              obtain ⟨hstb, houtb, hrawb⟩ := ihb _ _ _ _ _ _ _ htriv hwsvb hb h u
                (by omega) hsafe'
              refine ⟨hstv.trans hstb, houtb, ?_⟩
              intro hraw
              apply hrawb
              simp only [mem_env_free_vars_cons, Bool.or_eq_false_iff]
              refine ⟨?_, hraw⟩
              cases hfree : mem_int u (scheme_free_vars (Scheme.mk_scheme keys rt)) with
              | false => rfl
              | true =>
                  have hocc := occurs_of_mem_free_vars rt u
                    ((mem_scheme_free_vars u keys rt).mp hfree).1
                  change occurs_in u (resolve wtv wsv) = true at hocc
                  rw [houtv] at hocc
                  nomatch hocc

theorem w_infer_frozen (e : Env) (ex : Expr) (s : Subst) (c : Int) (f : Fuel)
    (t : Tyx) (s' : Subst) (c' : Int)
    (htri : triangular s) (hs : subst_below c s) (he : env_below c e)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c')) :
    ∀ u, u < c → mem_int u (env_free_vars e) = false →
      mem_int u (env_free_vars (env_resolve e s)) = false → env_quant_absent u e →
      mem_int u (env_free_vars (env_resolve e s')) = false ∧ occurs_in u t = false := by
  intro u huc hraw hresolved hquant
  have hsafe := env_exposure_safe_of_absent u s e hquant hresolved
  obtain ⟨hst, _, hout⟩ := w_infer_resolution_stable e ex s c f t s' c' htri hs he h u huc hsafe
  exact ⟨(hsafe.stable hst).not_free, hout hraw⟩

/-- Protected quantifiers are unbound, and free variables cannot expose
    them. These are precisely the starting conditions for freezing. -/
theorem env_exposure_safe_of_protected (P : List Int) (e : Env) (s : Subst) (u : Int)
    (hquant : env_quant_in_P P e)
    (hunbound : ∀ k, mem_int k P = true → bound_in k s = false)
    (hfree : ∀ v, mem_int v (env_free_vars e) = true →
      occurs_in u (resolve (Tyx.tvar v) s) = false) :
    env_exposure_safe u s e := by
  induction e with
  | enil => trivial
  | econs x sch tail ih =>
      cases sch with
      | mk_scheme keys body =>
          refine ⟨?_, ih hquant.2 ?_⟩
          · intro v hv hcondition
            cases hkey : mem_int v keys with
            | false =>
                have hvfree := (mem_scheme_free_vars v keys body).mpr
                  ⟨mem_free_vars_of_occurs _ _ hv, hkey⟩
                apply hfree
                simp only [mem_env_free_vars_cons, Bool.or_eq_true_iff]
                exact Or.inl hvfree
            | true =>
                rw [resolve_unbound_self v s (hunbound v (hquant.1 v hkey))]
                cases heq : occurs_in u (Tyx.tvar v) with
                | false => rfl
                | true =>
                    have huv : u = v := of_decide_eq_true heq
                    subst v
                    cases hcondition with
                    | inl hne => exact absurd rfl hne
                    | inr hnot =>
                        rw [hkey] at hnot
                        nomatch hnot
          · intro v hv
            apply hfree
            simp only [mem_env_free_vars_cons, Bool.or_eq_true_iff]
            exact Or.inr hv

/-- THE MASTER INVARIANT — the simultaneous induction threading exposure
    freedom and key non-binding through type inference.  conjuncts:
    (1) protected keys stay unbound, (2) env-free variables never expose
    keys, (3) output type variables never expose keys, (4) universal
    preservation: any initially non-exposing variable stays non-exposing. -/

theorem w_infer_master (P : List Int) (e : Env) (ex : Expr) (s : Subst) (c : Int) (f : Fuel)
    (t : Tyx) (s' : Subst) (c' : Int)
    (htri : triangular s) (hs : subst_below c s) (he : env_below c e)
    (hkbound : ∀ k, mem_int k P = true → bound_in k s = false)
    (hknum : ∀ k, mem_int k P = true → k < c)
    (henvquant : env_quant_in_P P e)
    (henv : ∀ u, mem_int u (env_free_vars e) = true → ∀ k, mem_int k P = true →
      occurs_in k (resolve (Tyx.tvar u) s) = false)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c')) :
    (∀ k, mem_int k P = true → bound_in k s' = false) ∧
    (∀ u, mem_int u (env_free_vars e) = true → ∀ k, mem_int k P = true →
      occurs_in k (resolve (Tyx.tvar u) s') = false) ∧
    (∀ u, occurs_in u t = true → ∀ k, mem_int k P = true →
      occurs_in k (resolve (Tyx.tvar u) s') = false) ∧
    (∀ u, (∀ k, mem_int k P = true → occurs_in k (resolve (Tyx.tvar u) s) = false) →
      ∀ k, mem_int k P = true → occurs_in k (resolve (Tyx.tvar u) s') = false) := by
  induction ex generalizing P e s c f t s' c' with
  | eint n =>
      simp only [w_infer] at h
      injection h with hw
      injection hw with ht2 hs2 hc2
      subst ht2
      subst hs2
      refine ⟨hkbound, henv, ?_, fun u hu => hu⟩
      intro u hu
      simp only [occurs_in] at hu
      nomatch hu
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
                injection hw with ht2 hs2 hc2
                subst ht2
                subst hs2
                refine ⟨hkbound, henv, ?_, fun u hu => hu⟩
                intro u hu k hk
                have hsharp := instantiate_output_sharp svars body c next itype u hinst hu
                cases hsharp with
                | inl hbody =>
                    have hsf : mem_int u (scheme_free_vars (Scheme.mk_scheme svars body)) = true :=
                      (mem_scheme_free_vars u svars body).mpr ⟨mem_free_vars_of_occurs body u hbody.1, hbody.2⟩
                    have hef : mem_int u (env_free_vars e) = true :=
                      mem_env_free_of_lookup e x (Scheme.mk_scheme svars body) u hlook hsf
                    exact henv u hef k hk
                | inr hfresh =>
                    exact fresh_noexp u k c s hs hfresh.1 (hknum k hk)
      · nomatch h
  | elam x2 body2 ihl =>
      simp only [w_infer] at h
      split at h
      · rename_i wr hrec
        cases wr with
        | mk_wresult wt ws wc =>
            simp only [] at h
            injection h with hw
            injection hw with ht2 hs2 hc2
            subst ht2
            subst hs2
            have hcne : ∀ k, mem_int k P = true → occurs_in k (resolve (Tyx.tvar c) s) = false := by
              intro k hk
              exact fresh_noexp c k c s hs (Int.le_refl c) (hknum k hk)
            have henvext : ∀ u, mem_int u (env_free_vars (Env.econs x2 (mono_scheme (Tyx.tvar c)) e)) = true →
                ∀ k, mem_int k P = true → occurs_in k (resolve (Tyx.tvar u) s) = false := by
              intro u hu k hk
              rw [mem_env_free_vars_cons] at hu
              simp only [Bool.or_eq_true_iff] at hu
              cases hu with
              | inl hsch =>
                  have huc : u = c := mem_mono_tvar_scheme u c hsch
                  rw [huc]
                  exact hcne k hk
              | inr htl =>
                  exact henv u htl k hk
            have hsub1 : subst_below (c + 1) s := subst_below_mono c (c + 1) s hs (by omega)
            have hfreshc : below (c + 1) (Tyx.tvar c) := by
              intro v hv
              simp only [occurs_in] at hv
              have hvc : v = c := of_decide_eq_true hv
              omega
            have henv1 : env_below (c + 1) (Env.econs x2 (mono_scheme (Tyx.tvar c)) e) :=
              env_below_cons (c + 1) x2 (Tyx.tvar c) e hfreshc
                (env_below_mono c (c + 1) e he (by omega))
            have hknum1 : ∀ k, mem_int k P = true → k < c + 1 := by
              intro k hk
              have h1 := hknum k hk
              omega
            have henvq1 : env_quant_in_P P (Env.econs x2 (mono_scheme (Tyx.tvar c)) e) := by
              simp only [env_quant_in_P, mono_scheme]
              exact ⟨fun q hq => Bool.noConfusion hq, henvquant⟩
            obtain ⟨ih1, ih2, ih3, ih4⟩ := ihl P (Env.econs x2 (mono_scheme (Tyx.tvar c)) e) s (c + 1) f wt ws wc
              htri hsub1 henv1 hkbound hknum1 henvq1 henvext hrec
            have htri_ws : triangular ws := w_infer_triangular _ _ _ _ _ _ _ _ htri hrec
            refine ⟨ih1, ?_, ?_, ?_⟩
            · intro u hu k hk
              have hu2 : mem_int u (env_free_vars (Env.econs x2 (mono_scheme (Tyx.tvar c)) e)) = true := by
                rw [mem_env_free_vars_cons]
                simp only [Bool.or_eq_true_iff]
                exact Or.inr hu
              exact ih2 u hu2 k hk
            · intro u hu k hk
              simp only [occurs_in, occurs_in_list, Bool.or_false, Bool.or_eq_true_iff] at hu
              cases hu with
              | inl hur =>
                  have hcne2 : ∀ w, occurs_in w (Tyx.tvar c) = true → occurs_in k (resolve (Tyx.tvar w) ws) = false := by
                    intro w hw2
                    simp only [occurs_in] at hw2
                    have hwc : w = c := of_decide_eq_true hw2
                    rw [hwc]
                    exact ih4 c hcne k hk
                  exact resolve_output_var_no_exposure (Tyx.tvar c) ws htri_ws u k hur hcne2
              | inr hut =>
                  exact ih3 u hut k hk
            · exact ih4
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
                    injection hw with ht2 hs2 hc2
                    subst ht2
                    subst hs2
                    subst hc2
                    have htrif : triangular wsf := w_infer_triangular _ _ _ _ _ _ _ _ htri hrecf
                    obtain ⟨hlef, hwtf, hwsf⟩ := w_infer_below _ _ _ _ _ _ _ _ he hs hrecf
                    obtain ⟨f1, f2, f3, f4⟩ := ihf P e s c f wtf wsf wcf htri hs he hkbound hknum henvquant henv hrecf
                    have hknumf : ∀ k, mem_int k P = true → k < wcf := by
                      intro k hk
                      have h1 := hknum k hk
                      omega
                    have htria : triangular wsa := w_infer_triangular _ _ _ _ _ _ _ _ htrif hreca
                    obtain ⟨hlea, hwta, hwsa⟩ := w_infer_below _ _ _ _ _ _ _ _
                      (env_below_mono c wcf e he hlef) hwsf hreca
                    obtain ⟨a1, a2, a3, a4⟩ := iha P e wsf wcf f wta wsa wca
                      htrif hwsf (env_below_mono c wcf e he hlef) f1 hknumf henvquant f2 hreca
                    have hknuma : ∀ k, mem_int k P = true → k < wca := by
                      intro k hk
                      have h1 := hknum k hk
                      omega
                    have hcwtf : ∀ w, occurs_in w wtf = true → ∀ k, mem_int k P = true →
                        occurs_in k (resolve (Tyx.tvar w) wsa) = false := by
                      intro w hw k hk
                      exact a4 w (fun k2 hk2 => f3 w hw k2 hk2) k hk
                    have hcwta : ∀ w, occurs_in w wta = true → ∀ k, mem_int k P = true →
                        occurs_in k (resolve (Tyx.tvar w) wsa) = false := a3
                    have hcwca : ∀ k, mem_int k P = true → occurs_in k (resolve (Tyx.tvar wca) wsa) = false := by
                      intro k hk
                      exact fresh_noexp wca k wca wsa hwsa (Int.le_refl wca) (hknuma k hk)
                    have hcin1 : ∀ k, mem_int k P = true → ∀ w, occurs_in w wtf = true →
                        occurs_in k (resolve (Tyx.tvar w) wsa) = false := by
                      intro k hk w hw
                      exact hcwtf w hw k hk
                    have hcin2 : ∀ k, mem_int k P = true → ∀ w, occurs_in w (Tyx.tfun [wta] (Tyx.tvar wca)) = true →
                        occurs_in k (resolve (Tyx.tvar w) wsa) = false := by
                      intro k hk w hw
                      simp only [occurs_in, occurs_in_list, Bool.or_false, Bool.or_eq_true_iff] at hw
                      cases hw with
                      | inl hwt =>
                          exact hcwta w hwt k hk
                      | inr hwca =>
                          have hwc : w = wca := of_decide_eq_true hwca
                          rw [hwc]
                          exact hcwca k hk
                    have hub : ∀ k, mem_int k P = true → bound_in k fs = false := by
                      intro k hk
                      exact (unify_never_binds_clean f k).1 wtf (Tyx.tfun [wta] (Tyx.tvar wca)) wsa fs
                        htria hu (a1 k hk) (hcin1 k hk) (hcin2 k hk)
                    refine ⟨hub, ?_, ?_, ?_⟩
                    · intro u hu2 k hk
                      exact (unify_preserves_no_exposure f k).1 wtf (Tyx.tfun [wta] (Tyx.tvar wca)) wsa fs
                        htria hu (hcin1 k hk) (hcin2 k hk) u (a2 u hu2 k hk)
                    · intro u hu2 k hk
                      simp only [occurs_in] at hu2
                      have hwc : u = wca := of_decide_eq_true hu2
                      rw [hwc]
                      exact (unify_preserves_no_exposure f k).1 wtf (Tyx.tfun [wta] (Tyx.tvar wca)) wsa fs
                        htria hu (hcin1 k hk) (hcin2 k hk) wca (hcwca k hk)
                    · intro u hu3 k hk
                      exact (unify_preserves_no_exposure f k).1 wtf (Tyx.tfun [wta] (Tyx.tvar wca)) wsa fs
                        htria hu (hcin1 k hk) (hcin2 k hk) u (a4 u (f4 u hu3) k hk)
                  · nomatch h
            · nomatch h
      · nomatch h
  | elet x2 bv bb ihl ihr =>
      simp only [w_infer] at h
      split at h
      · rename_i wrv hrecv
        cases wrv with
        | mk_wresult wtv wsv wcv =>
            simp only [] at h
            have htriv : triangular wsv := w_infer_triangular _ _ _ _ _ _ _ _ htri hrecv
            obtain ⟨hle1, hwtvb, hwsvb⟩ := w_infer_below _ _ _ _ _ _ _ _ he hs hrecv
            obtain ⟨v1, v2, v3, v4⟩ := ihl P e s c f wtv wsv wcv htri hs he hkbound hknum henvquant henv hrecv
            have hgenstruct : generalize (env_free_vars (env_resolve e wsv)) (resolve wtv wsv) =
                Scheme.mk_scheme (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) (resolve wtv wsv) := rfl
            rw [hgenstruct] at h
            have hmemG : ∀ v2, mem_int v2 (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) = true ↔ occurs_in v2 (resolve wtv wsv) = true ∧ mem_int v2 (env_free_vars (env_resolve e wsv)) = false := by
              intro v2
              rw [mem_dedupe_int]
              constructor
              · intro hm
                have hf := (mem_filter_not_in v2 (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv))).mp hm
                exact ⟨occurs_of_mem_free_vars (resolve wtv wsv) v2 hf.1, hf.2⟩
              · intro hm
                exact (mem_filter_not_in v2 (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv))).mpr ⟨mem_free_vars_of_occurs (resolve wtv wsv) v2 hm.1, hm.2⟩
            have hkP'bound : ∀ k, mem_int k (append_int (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) P) = true → bound_in k wsv = false := by
              intro k hk
              rw [mem_append_int] at hk
              simp only [Bool.or_eq_true_iff] at hk
              cases hk with
              | inl hkg =>
                  have hm := (hmemG k).mp hkg
                  exact output_vars_unbound wtv wsv htriv k hm.1
              | inr hkp =>
                  exact v1 k hkp
            have hkP'num : ∀ k, mem_int k (append_int (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) P) = true → k < wcv := by
              intro k hk
              rw [mem_append_int] at hk
              simp only [Bool.or_eq_true_iff] at hk
              cases hk with
              | inl hkg =>
                  have hm := (hmemG k).mp hkg
                  have hb2 : below wcv (resolve wtv wsv) := below_resolve wcv wtv wsv hwtvb hwsvb
                  exact hb2 k hm.1
              | inr hkp =>
                  have h1 := hknum k hkp
                  omega
            have hrtvbelow : below wcv (resolve wtv wsv) := below_resolve wcv wtv wsv hwtvb hwsvb
            have henv1 : env_below wcv (Env.econs x2 (Scheme.mk_scheme (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) (resolve wtv wsv)) e) := by
              simp only [env_below]
              exact ⟨hrtvbelow, env_below_mono c wcv e he hle1⟩
            have henvq1 : env_quant_in_P (append_int (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) P) (Env.econs x2 (Scheme.mk_scheme (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) (resolve wtv wsv)) e) := by
              simp only [env_quant_in_P]
              constructor
              · intro q hq
                rw [mem_append_int]
                simp only [Bool.or_eq_true_iff]
                exact Or.inl hq
              · apply env_quant_in_P_mono P _ e _ henvquant
                intro q hq
                rw [mem_append_int]
                simp only [Bool.or_eq_true_iff]
                exact Or.inr hq
            have henvext : ∀ u, mem_int u (env_free_vars (Env.econs x2 (Scheme.mk_scheme (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) (resolve wtv wsv)) e)) = true →
                ∀ k, mem_int k (append_int (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) P) = true → occurs_in k (resolve (Tyx.tvar u) wsv) = false := by
              intro u hu k hk
              rw [mem_env_free_vars_cons] at hu
              simp only [Bool.or_eq_true_iff] at hu
              rw [mem_append_int] at hk
              simp only [Bool.or_eq_true_iff] at hk
              cases hu with
              | inl hsch =>
                  have hsf := (mem_scheme_free_vars u (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) (resolve wtv wsv)).mp hsch
                  have huocc : occurs_in u (resolve wtv wsv) = true := occurs_of_mem_free_vars (resolve wtv wsv) u hsf.1
                  have huunb : bound_in u wsv = false := output_vars_unbound wtv wsv htriv u huocc
                  have hself : resolve (Tyx.tvar u) wsv = Tyx.tvar u := resolve_unbound_self u wsv huunb
                  rw [hself]
                  simp only [occurs_in]
                  cases hku : decide (k = u) with
                  | false => rfl
                  | true =>
                      exfalso
                      have hkequ : k = u := of_decide_eq_true hku
                      cases hk with
                      | inl hkg =>
                          rw [hkequ] at hkg
                          rw [hsf.2] at hkg
                          exact Bool.noConfusion hkg
                      | inr hkp =>
                          rw [hkequ] at hkp
                          have hunotinG : mem_int u (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv))) = false := by
                            have h1 := hsf.2
                            rw [mem_dedupe_int] at h1
                            exact h1
                          have huenvfr : mem_int u (env_free_vars (env_resolve e wsv)) = true :=
                            mem_notin_filter_of_notmem u (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)) hsf.1 hunotinG
                          exact env_P_not_free_in_resolve P e wsv u hkp v1 henvquant v2 huenvfr
              | inr htl =>
                  by_cases hkp : mem_int k P = true
                  · exact v2 u htl k hkp
                  · have hknP : mem_int k P = false := by
                      cases hkp2 : mem_int k P with
                      | true => exact absurd hkp2 hkp
                      | false => rfl
                    have hkg : mem_int k (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) = true := by
                      cases hk with
                      | inl h2 => exact h2
                      | inr h2 => exact absurd h2 hkp
                    have hmk := (hmemG k).mp hkg
                    have habs : env_quant_absent k e := env_quant_absent_of_P P e k henvquant hknP
                    cases hexp : occurs_in k (resolve (Tyx.tvar u) wsv) with
                    | false => rfl
                    | true =>
                        exfalso
                        have hmem := env_embed_expose u k e wsv htl hexp habs
                        rw [hmem] at hmk
                        exact Bool.noConfusion hmk.2
            obtain ⟨b1, b2, b3, b4⟩ := ihr (append_int (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) P) (Env.econs x2 (Scheme.mk_scheme (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) (resolve wtv wsv)) e) wsv wcv f t s' c'
              htriv hwsvb henv1 hkP'bound hkP'num henvq1 henvext h
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro k hk
              apply b1
              rw [mem_append_int]
              simp only [Bool.or_eq_true_iff]
              exact Or.inr hk
            · intro u hu k hk
              apply b2
              · rw [mem_env_free_vars_cons]
                simp only [Bool.or_eq_true_iff]
                exact Or.inr hu
              · rw [mem_append_int]
                simp only [Bool.or_eq_true_iff]
                exact Or.inr hk
            · intro u hu k hk
              apply b3 u hu
              rw [mem_append_int]
              simp only [Bool.or_eq_true_iff]
              exact Or.inr hk
            · intro u hu k hk
              by_cases huG : mem_int u (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) = true
              · have hub1 : bound_in u s' = false := by
                  apply b1
                  rw [mem_append_int]
                  simp only [Bool.or_eq_true_iff]
                  exact Or.inl huG
                rw [resolve_unbound_self u s' hub1]
                simp only [occurs_in]
                cases hku : decide (k = u) with
                | false => rfl
                | true =>
                    exfalso
                    have hkequ : k = u := of_decide_eq_true hku
                    rw [hkequ] at hk
                    have hub0 : bound_in u s = false := hkbound u hk
                    have hres : resolve (Tyx.tvar u) s = Tyx.tvar u := resolve_unbound_self u s hub0
                    have hcc := hu u hk
                    rw [hres] at hcc
                    have htr : occurs_in u (Tyx.tvar u) = true := decide_eq_true rfl
                    rw [htr] at hcc
                    exact Bool.noConfusion hcc
              · by_cases hno :
                    ∀ k2, mem_int k2 (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) = true →
                      occurs_in k2 (resolve (Tyx.tvar u) wsv) = false
                · apply b4
                  · intro k2 hk2
                    rw [mem_append_int, Bool.or_eq_true_iff] at hk2
                    exact hk2.elim (hno k2) (v4 u hu k2)
                  · rw [mem_append_int, Bool.or_eq_true_iff]
                    exact Or.inr hk
                · have hkp : mem_int k (append_int (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv)) (free_vars (resolve wtv wsv)))) P) = true := by
                    rw [mem_append_int, Bool.or_eq_true_iff]
                    exact Or.inr hk
                  have hsafe := env_exposure_safe_of_protected _ _ wsv k henvq1 hkP'bound
                    (fun v hv => henvext v hv k hkp)
                  obtain ⟨hst, _, _⟩ := w_infer_resolution_stable _ bb wsv wcv f t s' c'
                    htriv hwsvb henv1 h k (hkP'num k hkp) hsafe
                  exact hst.2 u (v4 u hu k hk)
      · nomatch h


theorem env_quant_absent_fresh (P : List Int) (e : Env) (c u : Int)
    (hnum : ∀ k, mem_int k P = true → k < c)
    (hquant : env_quant_in_P P e) (hu : c ≤ u) : env_quant_absent u e := by
  apply env_quant_absent_of_P P e u hquant
  cases hmem : mem_int u P with
  | false => rfl
  | true => have := hnum u hmem; omega

/-- Inference can introduce a fresh variable into an older type only
    through the free variables of its resolved input environment. -/
theorem w_infer_old_type_no_exposure (P : List Int) (e : Env) (ex : Expr)
    (s : Subst) (c : Int) (f : Fuel) (t : Tyx) (s' : Subst) (c' : Int)
    (htri : triangular s) (hs : subst_below c s) (he : env_below c e)
    (hnum : ∀ k, mem_int k P = true → k < c)
    (hquant : env_quant_in_P P e)
    (hub : ∀ k, mem_int k P = true → bound_in k s = false)
    (hub' : ∀ k, mem_int k P = true → bound_in k s' = false)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c'))
    (u : Int) (hu : c ≤ u) (hnotfree : mem_int u (env_free_vars (env_resolve e s')) = false)
    (old : Tyx) (hold : below c old) :
    occurs_in u (resolve old s') = false := by
  have hext := w_infer_extends _ _ _ _ _ _ _ _ htri h
  have hqu := env_quant_absent_fresh P e c u hnum hquant hu
  rw [reresolve old s s' hext htri]
  cases hexposes : occurs_in u (resolve (resolve old s) s') with
  | false => rfl
  | true =>
      obtain ⟨v, hv, hnew⟩ := occurs_resolve_source _ _ _ hexposes
      have hvc := below_resolve c old s hold hs v hv
      have hvunb := output_vars_unbound old s htri v hv
      have hclean_from_unbound (hv' : bound_in v s' = false) : False := by
        rw [resolve_unbound_self v s' hv'] at hnew
        have huv : u = v := of_decide_eq_true hnew
        omega
      cases hvP : mem_int v P with
      | true => exact (hclean_from_unbound (hub' v hvP)).elim
      | false =>
          cases hvfree : mem_int v (env_free_vars (env_resolve e s)) with
          | false =>
              have hvquant := env_quant_absent_of_P P e v hquant hvP
              have hsafe := env_exposure_safe_of_absent v s e hvquant hvfree
              obtain ⟨hst, _, _⟩ := w_infer_resolution_stable _ _ _ _ _ _ _ _
                htri hs he h v hvc hsafe
              exact (hclean_from_unbound (hst.1 hvunb)).elim
          | true =>
              obtain ⟨w, hwfree, hwold⟩ := env_resolve_source_free P e s v hquant hub hvfree
              have hwnew := occurs_resolve_embed v u (resolve (Tyx.tvar w) s) s' hwold hnew
              rw [← reresolve (Tyx.tvar w) s s' hext htri] at hwnew
              have hbad := env_embed_expose w u e s' hwfree hwnew hqu
              rw [hnotfree] at hbad
              nomatch hbad

/-- Generalizing a variable seals it inside the scheme. A variable that
    was already below the starting counter either stays available through
    the environment or is absent from the resolved inferred type. -/
theorem w_generalized_fresh (P : List Int) (e : Env) (ex : Expr) (s : Subst)
    (c : Int) (f : Fuel) (t : Tyx) (s' : Subst) (c' : Int)
    (htri : triangular s) (hs : subst_below c s) (he : env_below c e)
    (hquant : env_quant_in_P P e)
    (hclean : ∀ v, occurs_in v t = true → ∀ k, mem_int k P = true →
      occurs_in k (resolve (Tyx.tvar v) s') = false)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c'))
    (u : Int) (hout : occurs_in u (resolve t s') = true)
    (hfree : mem_int u (env_free_vars (env_resolve e s')) = false) : c ≤ u := by
  have huP : mem_int u P = false := by
    cases hkey : mem_int u P with
    | false => rfl
    | true =>
        obtain ⟨v, hv, hvout⟩ := occurs_resolve_source _ _ _ hout
        rw [hclean v hv u hkey] at hvout
        nomatch hvout
  by_cases hle : c ≤ u
  · exact hle
  have hu : u < c := by omega
  have htri' := w_infer_triangular _ _ _ _ _ _ _ _ htri h
  have hext := w_infer_extends _ _ _ _ _ _ _ _ htri h
  have hbound := output_vars_unbound t s' htri' u hout
  have hfree_init : mem_int u (env_free_vars (env_resolve e s)) = false := by
    cases hfree0 : mem_int u (env_free_vars (env_resolve e s)) with
    | false => rfl
    | true =>
        have hbad := env_resolve_free_survives e s s' u hext htri hbound hfree0
        rw [hfree] at hbad
        nomatch hbad
  have hqu := env_quant_absent_of_P P e u hquant huP
  have hsafe := env_exposure_safe_of_absent u s e hqu hfree_init
  obtain ⟨_, hbad, _⟩ := w_infer_resolution_stable _ _ _ _ _ _ _ _ htri hs he h u hu hsafe
  rw [hbad] at hout
  nomatch hout


private structure ProtectedEnv (P : List Int) (e : Env) (s : Subst) (c : Int) : Prop where
  unbound : ∀ u, mem_int u P = true → bound_in u s = false
  below : ∀ u, mem_int u P = true → u < c
  quantified : env_quant_in_P P e
  noExposure : ∀ v, mem_int v (env_free_vars e) = true → ∀ u, mem_int u P = true →
    occurs_in u (resolve (Tyx.tvar v) s) = false

private theorem ProtectedEnv.at_stable {P : List Int} {e : Env} {s s' : Subst} {c : Int}
    (h : ProtectedEnv P e s c)
    (hstable : ∀ u, mem_int u P = true → ResolutionStable u s s') :
    ProtectedEnv P e s' c :=
  ⟨fun u hu => (hstable u hu).1 (h.unbound u hu), h.below, h.quantified,
    fun v hv u hu => (hstable u hu).2 v (h.noExposure v hv u hu)⟩

private theorem ProtectedEnv.infer {P : List Int} {e : Env} {ex : Expr}
    {s s' : Subst} {c c' : Int} {f : Fuel} {t : Tyx}
    (hp : ProtectedEnv P e s c) (htri : triangular s) (hs : subst_below c s)
    (he : env_below c e) (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c')) :
    ProtectedEnv P e s' c' ∧
    (∀ v, occurs_in v t = true → ∀ k, mem_int k P = true →
      occurs_in k (resolve (Tyx.tvar v) s') = false) ∧
    (∀ k, mem_int k P = true → ResolutionStable k s s') := by
  obtain ⟨hub, henv, hout, _⟩ := w_infer_master P e ex s c f t s' c'
    htri hs he hp.unbound hp.below hp.quantified hp.noExposure h
  obtain ⟨hmono, _, _⟩ := w_infer_below e ex s c f t s' c' he hs h
  exact ⟨⟨hub, fun u hu => by have := hp.below u hu; omega, hp.quantified, henv⟩, hout,
    fun u hu =>
      (w_infer_resolution_stable e ex s c f t s' c' htri hs he h u (hp.below u hu)
        (env_exposure_safe_of_protected P e s u hp.quantified hp.unbound
          (fun v hv => hp.noExposure v hv u hu))).1⟩


private abbrev generalization_keys (e : Env) (t : Tyx) (s : Subst) : List Int :=
  dedupe_int (filter_not_in (env_free_vars (env_resolve e s)) (free_vars (resolve t s)))

private theorem mem_generalization_keys (e : Env) (t : Tyx) (s : Subst) (u : Int) :
    mem_int u (generalization_keys e t s) = true ↔
      occurs_in u (resolve t s) = true ∧ mem_int u (env_free_vars (env_resolve e s)) = false :=
  mem_generalize_svars _ _ _

private theorem generalization_free (e : Env) (t : Tyx) (s : Subst) (u : Int)
    (hu : mem_int u (scheme_free_vars (Scheme.mk_scheme (generalization_keys e t s) (resolve t s))) = true) :
    mem_int u (env_free_vars (env_resolve e s)) = true := by
  obtain ⟨hb, hq⟩ := (mem_scheme_free_vars u _ _).mp hu
  cases he : mem_int u (env_free_vars (env_resolve e s)) with
  | true => rfl
  | false =>
      have hm := (mem_generalization_keys e t s u).mpr ⟨occurs_of_mem_free_vars _ _ hb, he⟩
      rw [hq] at hm
      nomatch hm

private theorem ProtectedEnv.lambda {P : List Int} {e : Env} {s : Subst} {c : Int}
    (hp : ProtectedEnv P e s c) (hs : subst_below c s) (x : Int) :
    ProtectedEnv P (Env.econs x (mono_scheme (Tyx.tvar c)) e) s (c + 1) := by
  refine ⟨hp.unbound, fun u hu => by have := hp.below u hu; omega, ⟨?_, hp.quantified⟩, ?_⟩
  · intro u hu
    nomatch hu
  · intro v hv u hu
    simp only [mem_env_free_vars_cons, Bool.or_eq_true_iff] at hv
    cases hv with
    | inr ht => exact hp.noExposure v ht u hu
    | inl hh =>
        rw [mem_scheme_free_mono] at hh
        have hv' : v = c := of_decide_eq_true (occurs_of_mem_free_vars _ _ hh)
        subst v
        exact fresh_noexp c u c s hs (by omega) (hp.below u hu)

private theorem ProtectedEnv.extend_scheme {P : List Int} {e : Env} {s : Subst} {c : Int}
    (hp : ProtectedEnv P e s c) (hs : subst_below c s) (htri : triangular s)
    (x : Int) (t : Tyx) (ht : Unify.below c t) :
    ProtectedEnv (append_int (generalization_keys e t s) P)
      (Env.econs x (Scheme.mk_scheme (generalization_keys e t s) (resolve t s)) e) s c := by
  have hbound (u : Int) (hu : mem_int u (generalization_keys e t s) = true) :
      bound_in u s = false :=
    output_vars_unbound t s htri u ((mem_generalization_keys e t s u).mp hu).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [mem_append_int, Bool.or_eq_true_iff] at hu
    exact hu.elim (hbound u) (hp.unbound u)
  · intro u hu
    rw [mem_append_int, Bool.or_eq_true_iff] at hu
    exact hu.elim (fun hq => below_resolve c t s ht hs u ((mem_generalization_keys e t s u).mp hq).1) (hp.below u)
  · constructor
    · intro u hu
      rw [mem_append_int, Bool.or_eq_true_iff]
      exact Or.inl hu
    · apply env_quant_in_P_mono P _ e _ hp.quantified
      intro u hu
      rw [mem_append_int, Bool.or_eq_true_iff]
      exact Or.inr hu
  · intro v hv u hu
    simp only [mem_env_free_vars_cons, Bool.or_eq_true_iff] at hv
    rw [mem_append_int, Bool.or_eq_true_iff] at hu
    cases hv with
    | inl hh =>
        obtain ⟨htv, hvkey⟩ := (mem_scheme_free_vars v _ _).mp hh
        have hvocc := occurs_of_mem_free_vars _ _ htv
        have hvbound := output_vars_unbound t s htri v hvocc
        rw [resolve_unbound_self v s hvbound]
        cases heq : occurs_in u (Tyx.tvar v) with
        | false => rfl
        | true =>
            have huv : u = v := of_decide_eq_true heq
            subst u
            cases hu with
            | inl hk => rw [hvkey] at hk; nomatch hk
            | inr hk =>
                exact (env_P_not_free_in_resolve P e s v hk hp.unbound hp.quantified hp.noExposure
                  (generalization_free e t s v hh)).elim
    | inr ht =>
        cases hu with
        | inr hk => exact hp.noExposure v ht u hk
        | inl hk =>
            cases hP : mem_int u P with
            | true => exact hp.noExposure v ht u hP
            | false =>
                cases hexposes : occurs_in u (resolve (Tyx.tvar v) s) with
                | false => rfl
                | true =>
                    have hfree := env_embed_expose v u e s ht hexposes
                      (env_quant_absent_of_P P e u hp.quantified hP)
                    have hno := ((mem_generalization_keys e t s u).mp hk).2
                    rw [hfree] at hno
                    nomatch hno

private theorem env_quant_in_P_lookup (P : List Int) (e : Env) (x : Int)
    (keys : List Int) (body : Tyx) (hq : env_quant_in_P P e)
    (hlook : env_lookup x e = some (Scheme.mk_scheme keys body)) :
    ∀ k, mem_int k keys = true → mem_int k P = true := by
  induction e with
  | enil => nomatch hlook
  | econs y sch tail ih =>
      cases sch with
      | mk_scheme ys tbody =>
          simp only [env_lookup] at hlook
          split at hlook
          · injection hlook with heq
            injection heq with hkeys _
            subst ys
            exact hq.1
          · exact ih hq.2 hlook

private theorem ProtectedEnv.apart_lookup {P : List Int} {e : Env} {s : Subst} {c : Int}
    (hp : ProtectedEnv P e s c) (x : Int) (keys : List Int) (body : Tyx)
    (hlook : env_lookup x e = some (Scheme.mk_scheme keys body)) : scheme_apart s keys body := by
  have hq := env_quant_in_P_lookup P e x keys body hp.quantified hlook
  refine ⟨fun k hk => hp.unbound k (hq k hk), ?_⟩
  intro v hv hvkey k hk
  have hf := (mem_scheme_free_vars v keys body).mpr ⟨mem_free_vars_of_occurs _ _ hv, hvkey⟩
  exact hp.noExposure v (mem_env_free_of_lookup e x _ v hlook hf) k (hq k hk)

private structure HiddenVariable (u : Int) (e : Env) (t : Tyx) (s : Subst) : Prop where
  unbound : bound_in u s = false
  unquantified : env_quant_absent u e
  absentEnv : mem_int u (env_free_vars (env_resolve e s)) = false
  absentType : occurs_in u (resolve t s) = false

private def SoundContinuation (P : List Int) (e : Env) (t : Tyx) (s : Subst)
    (c c' : Int) (target : Subst) : Prop :=
  (∀ u, mem_int u P = true → ResolutionStable u s target) ∧
  (∀ u, c ≤ u → u < c' → HiddenVariable u e t s → ResolutionStable u s target)

private theorem resolution_env_tail (u x : Int) (keys : List Int) (t : Tyx) (e : Env) (s : Subst)
    (h : mem_int u (env_free_vars (env_resolve (Env.econs x (Scheme.mk_scheme keys t) e) s)) = false) :
    mem_int u (env_free_vars (env_resolve e s)) = false := by
  simp only [env_resolve, mem_env_free_vars_cons, Bool.or_eq_false_iff] at h
  exact h.2

private theorem app_stable {u c : Int} {sf sa : Subst} {wtf wta : Tyx} {f : Fuel}
    (htri : triangular sf) (hs : subst_below c sf) (huc : u < c)
    (hf : occurs_in u (resolve wtf sf) = false) (ha : occurs_in u (resolve wta sf) = false)
    (h : unify wtf (Tyx.tfun [wta] (Tyx.tvar c)) sf f = some sa) :
    ResolutionStable u sf sa ∧ occurs_in u (resolve (Tyx.tvar c) sa) = false := by
  have hc := fresh_noexp c u c sf hs (by omega) huc
  have hr : occurs_in u (resolve (Tyx.tfun [wta] (Tyx.tvar c)) sf) = false := by
    simp only [resolve, resolve_list, occurs_in, occurs_in_list, ha, hc, Bool.false_or]
  have hstable := unify_resolution_stable u wtf _ sf sa f htri h hf hr
  exact ⟨hstable, hstable.2 c hc⟩

/-- Inference remains sound after extensions that preserve the variables
    hidden by local lets and the quantifiers of the input environment. -/
private theorem w_sound_with_extension (P : List Int) (e : Env) (ex : Expr)
    (s : Subst) (c : Int) (f : Fuel) (t : Tyx) (s' : Subst) (c' : Int)
    (target : Subst)
    (htri : triangular s) (hs : subst_below c s) (he : env_below c e)
    (hp : ProtectedEnv P e s c)
    (hfuture : Extends target s') (hstable : SoundContinuation P e t s' c c' target)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c')) :
    HasTypeHM (env_resolve e target) ex (resolve t target) := by
  induction ex generalizing P e s c f t s' c' with
  | eint n =>
      simp only [w_infer] at h
      injection h with hw
      injection hw with ht _ _
      subst t
      simp only [resolve]
      exact HasTypeHM.ty_int _ _
  | evar x =>
      simp only [w_infer] at h
      cases hlook : env_lookup x e with
      | none => rw [hlook] at h; nomatch h
      | some sch =>
          rw [hlook] at h
          simp only [] at h
          cases sch with
          | mk_scheme keys body =>
              cases hinst : instantiate (Scheme.mk_scheme keys body) c with
              | mk_inst ty next =>
                  rw [hinst] at h
                  injection h with hw
                  injection hw with ht hsub _
                  subst t
                  subst s'
                  have hapart := (hp.at_stable hstable.1).apart_lookup x keys body hlook
                  obtain ⟨rs, hrs, _, hcommute⟩ := instantiate_resolve_commute_refined
                    keys body c ty next target hinst hapart.1 hapart.2
                  refine HasTypeHM.ty_var _ _ keys (resolve body target) _ (env_lookup_resolve _ _ _ _ _ hlook)
                    ⟨map_vals (fun t => resolve t target) rs, ?_, hcommute.symm⟩
                  intro k hk
                  rw [map_vals_bound] at hk
                  exact build_renaming_keys _ _ _ _ _ hrs hk
  | elam x body ih =>
      simp only [w_infer] at h
      cases hrec : w_infer (Env.econs x (mono_scheme (Tyx.tvar c)) e) body s (c + 1) f with
      | none => rw [hrec] at h; nomatch h
      | some wr =>
          rw [hrec] at h
          cases wr with
          | mk_wresult wt ws wc =>
              injection h with hw
              injection hw with ht hsub hc
              subst t
              subst s'
              subst c'
              have he' := env_below_cons (c + 1) x (Tyx.tvar c) e
                (by intro v hv; have hv' : v = c := of_decide_eq_true hv; omega)
                (env_below_mono c (c + 1) e he (by omega))
              have htri' := w_infer_triangular _ _ _ _ _ _ _ _ htri hrec
              have hstable' : SoundContinuation P (Env.econs x (mono_scheme (Tyx.tvar c)) e)
                  wt ws (c + 1) wc target := by
                refine ⟨hstable.1, ?_⟩
                intro u hu hw hhidden
                apply hstable.2 u (by omega) hw
                have henv := hhidden.absentEnv
                simp only [mono_scheme, env_resolve, mem_env_free_vars_cons, Bool.or_eq_false_iff] at henv
                have hdomain := henv.1
                rw [← mono_scheme, mem_scheme_free_mono] at hdomain
                have hdom : occurs_in u (resolve (Tyx.tvar c) ws) = false := by
                  rw [occurs_mem_free_vars]
                  exact hdomain
                refine ⟨hhidden.unbound, hhidden.unquantified.2, henv.2, ?_⟩
                simp only [resolve, resolve_list, resolve_idem _ _ htri',
                  occurs_in, occurs_in_list, hdom, hhidden.absentType, Bool.false_or]
              have hbody := ih _ _ _ _ _ _ _ _ htri
                (subst_below_mono c (c + 1) s hs (by omega)) he' (hp.lambda hs x) hfuture hstable' hrec
              rw [show resolve (Tyx.tfun [resolve (Tyx.tvar c) ws] wt) target =
                  Tyx.tfun [resolve (Tyx.tvar c) target] (resolve wt target) by
                simp only [resolve, resolve_list]
                rw [← reresolve (Tyx.tvar c) ws target hfuture htri']]
              exact HasTypeHM.ty_lam _ _ _ _ _ hbody
  | eapp ef ea ihf iha =>
      simp only [w_infer] at h
      cases hrecf : w_infer e ef s c f with
      | none => rw [hrecf] at h; nomatch h
      | some wrf =>
          rw [hrecf] at h
          cases wrf with
          | mk_wresult wtf wsf wcf =>
              simp only [] at h
              cases hreca : w_infer e ea wsf wcf f with
              | none => rw [hreca] at h; nomatch h
              | some wra =>
                  rw [hreca] at h
                  cases wra with
                  | mk_wresult wta wsa wca =>
                      simp only [] at h
                      cases hu : unify wtf (Tyx.tfun [wta] (Tyx.tvar wca)) wsa f with
                      | none => rw [hu] at h; nomatch h
                      | some fs2 =>
                          rw [hu] at h
                          injection h with hw
                          injection hw with ht hsub hc
                          subst t
                          subst s'
                          subst c'
                          obtain ⟨hlef, hwtfb, hwsfb⟩ := w_infer_below _ _ _ _ _ _ _ _ he hs hrecf
                          have hef := env_below_mono c wcf e he hlef
                          have htrif := w_infer_triangular _ _ _ _ _ _ _ _ htri hrecf
                          obtain ⟨hlea, _, hwsab⟩ := w_infer_below _ _ _ _ _ _ _ _ hef hwsfb hreca
                          have htria := w_infer_triangular _ _ _ _ _ _ _ _ htrif hreca
                          have hexta := w_infer_extends _ _ _ _ _ _ _ _ htrif hreca
                          have hextu := (unify_extends f).1 _ _ _ _ hu
                          have hftarget := extends_trans (extends_trans hfuture hextu) hexta
                          have hatarget := extends_trans hfuture hextu
                          obtain ⟨hpf, houtf, _⟩ := hp.infer htri hs he hrecf
                          obtain ⟨hpa, houta, hstab_a⟩ := hpf.infer htrif hwsfb hef hreca
                          have hclean_of_output (ty : Tyx) (su : Subst) (u : Int)
                              (hclean : ∀ v, occurs_in v ty = true →
                                occurs_in u (resolve (Tyx.tvar v) su) = false) :
                              occurs_in u (resolve ty su) = false := by
                            cases hocc : occurs_in u (resolve ty su) with
                            | false => rfl
                            | true =>
                                obtain ⟨v, hv, hv'⟩ := occurs_resolve_source _ _ _ hocc
                                rw [hclean v hv] at hv'
                                nomatch hv'
                          have hkeyu (u : Int) (hmem : mem_int u P = true) : ResolutionStable u wsa fs2 := by
                            have hfc := hclean_of_output wtf wsf u (fun v hv => houtf v hv u hmem)
                            have hac := hclean_of_output wta wsa u (fun v hv => houta v hv u hmem)
                            exact (app_stable htria hwsab (hpa.below u hmem)
                              ((hstab_a u hmem).type wtf hfc) hac hu).1
                          have hhiddenu (u : Int) (hcu : c ≤ u) (hua : u < wca)
                              (hbound : bound_in u wsa = false) (hqu : env_quant_absent u e)
                              (hsafe : env_exposure_safe u wsa e)
                              (hfc : occurs_in u (resolve wtf wsa) = false)
                              (hac : occurs_in u (resolve wta wsa) = false) :
                              ResolutionStable u wsa target := by
                            obtain ⟨hst, hout⟩ := app_stable htria hwsab hua hfc hac hu
                            apply hst.trans
                            exact hstable.2 u hcu (by omega)
                              ⟨hst.1 hbound, hqu, (hsafe.stable hst).not_free, hout⟩
                          have hfut_f : SoundContinuation P e wtf wsf c wcf target := by
                            refine ⟨fun u hmem => (hstab_a u hmem).trans
                              ((hkeyu u hmem).trans (hstable.1 u hmem)), ?_⟩
                            intro u hcu huf hhidden
                            have hsafe := env_exposure_safe_of_absent u wsf e hhidden.unquantified hhidden.absentEnv
                            obtain ⟨hst, hac, _⟩ := w_infer_resolution_stable e ea wsf wcf f wta wsa wca
                              htrif hwsfb hef hreca u huf hsafe
                            exact hst.trans (hhiddenu u hcu (by omega) (hst.1 hhidden.unbound)
                              hhidden.unquantified (hsafe.stable hst) (hst.type wtf hhidden.absentType) hac)
                          have hfut_a : SoundContinuation P e wta wsa wcf wca target := by
                            refine ⟨fun u hmem => (hkeyu u hmem).trans (hstable.1 u hmem), ?_⟩
                            intro u hfu hua hhidden
                            have hfc := w_infer_old_type_no_exposure P e ea wsf wcf f wta wsa wca
                              htrif hwsfb hef hpf.below hpf.quantified hpf.unbound hpa.unbound hreca
                              u hfu hhidden.absentEnv wtf hwtfb
                            exact hhiddenu u (by omega) hua hhidden.unbound hhidden.unquantified
                              (env_exposure_safe_of_absent u wsa e hhidden.unquantified hhidden.absentEnv)
                              hfc hhidden.absentType
                          have hf_typed := ihf _ _ _ _ _ _ _ _ htri hs he hp hftarget hfut_f hrecf
                          have ha_typed := iha _ _ _ _ _ _ _ _ htrif hwsfb hef hpf hatarget hfut_a hreca
                          have hsound := (unify_sound f).1 wtf _ wsa fs2 htria hu
                          have hsound' := extends_preserve _ _ fs2 target hfuture hsound
                          simp only [resolve, resolve_list] at hsound'
                          rw [hsound'] at hf_typed
                          exact HasTypeHM.ty_app _ _ _ _ _ hf_typed ha_typed
  | elet x bound body ihv ihb =>
      simp only [w_infer] at h
      cases hrecv : w_infer e bound s c f with
      | none => rw [hrecv] at h; nomatch h
      | some wrv =>
          rw [hrecv] at h
          cases wrv with
          | mk_wresult wtv wsv wcv =>
              let keys := generalization_keys e wtv wsv
              let bodyEnv := Env.econs x (Scheme.mk_scheme keys (resolve wtv wsv)) e
              change w_infer bodyEnv body wsv wcv f = some (Wresult.mk_wresult t s' c') at h
              obtain ⟨hlev, hwtvb, hwsvb⟩ := w_infer_below _ _ _ _ _ _ _ _ he hs hrecv
              have htriv := w_infer_triangular _ _ _ _ _ _ _ _ htri hrecv
              have henvb : env_below wcv bodyEnv :=
                ⟨below_resolve _ _ _ hwtvb hwsvb, env_below_mono c wcv e he hlev⟩
              obtain ⟨hleb, _, _⟩ := w_infer_below _ _ _ _ _ _ _ _ henvb hwsvb h
              obtain ⟨hpv, houtv, _⟩ := hp.infer htri hs he hrecv
              have hpb : ProtectedEnv (append_int keys P) bodyEnv wsv wcv :=
                hpv.extend_scheme hwsvb htriv x wtv hwtvb
              obtain ⟨_, _, hstb⟩ := hpb.infer htriv hwsvb henvb h
              have hto_v := extends_trans hfuture (w_infer_extends _ _ _ _ _ _ _ _ htriv h)
              have hp_append (u : Int) (hu : mem_int u P = true) :
                  mem_int u (append_int keys P) = true := by
                rw [mem_append_int, Bool.or_eq_true_iff]
                exact Or.inr hu
              have hg_append (u : Int) (hu : mem_int u keys = true) :
                  mem_int u (append_int keys P) = true := by
                rw [mem_append_int, Bool.or_eq_true_iff]
                exact Or.inl hu
              have hgen_hidden (u : Int) (hu : mem_int u keys = true) :
                  ResolutionStable u wsv s' ∧ ResolutionStable u s' target ∧
                    HiddenVariable u e t s' := by
                obtain ⟨hou, hfree⟩ := (mem_generalization_keys e wtv wsv u).mp hu
                have hcu := w_generalized_fresh P e bound s c f wtv wsv wcv
                  htri hs he hp.quantified houtv hrecv u hou hfree
                have huc := hpb.below u (hg_append u hu)
                have hsafe := env_exposure_safe_of_protected _ bodyEnv wsv u
                  hpb.quantified hpb.unbound (fun v hv => hpb.noExposure v hv u (hg_append u hu))
                obtain ⟨hst, hout, _⟩ := w_infer_resolution_stable bodyEnv body wsv wcv f t s' c'
                  htriv hwsvb henvb h u huc hsafe
                have hhidden : HiddenVariable u e t s' :=
                  ⟨hst.1 (hpb.unbound u (hg_append u hu)),
                    env_quant_absent_fresh P e c u hp.below hp.quantified hcu,
                    resolution_env_tail _ _ _ _ _ _ (hsafe.stable hst).not_free, hout⟩
                exact ⟨hst, hstable.2 u hcu (by omega) hhidden, hhidden⟩
              have hfut_v : SoundContinuation P e wtv wsv c wcv target := by
                refine ⟨fun u hu => (hstb u (hp_append u hu)).trans (hstable.1 u hu), ?_⟩
                intro u hcu huc hhidden
                have hsafe : env_exposure_safe u wsv bodyEnv := by
                  refine ⟨scheme_exposure_safe.of_resolve htriv keys ?_,
                    env_exposure_safe_of_absent u wsv e hhidden.unquantified hhidden.absentEnv⟩
                  intro hocc
                  have hh := hhidden.absentType
                  rw [hh] at hocc
                  nomatch hocc
                obtain ⟨hst, hout, _⟩ := w_infer_resolution_stable bodyEnv body wsv wcv f t s' c'
                  htriv hwsvb henvb h u huc hsafe
                apply hst.trans
                exact hstable.2 u hcu (by omega) ⟨hst.1 hhidden.unbound, hhidden.unquantified,
                  resolution_env_tail _ _ _ _ _ _ (hsafe.stable hst).not_free, hout⟩
              have hfut_b : SoundContinuation (append_int keys P) bodyEnv t s' wcv c' target := by
                refine ⟨?_, ?_⟩
                · intro u hu
                  rw [mem_append_int, Bool.or_eq_true_iff] at hu
                  exact hu.elim (fun hkey => (hgen_hidden u hkey).2.1) (hstable.1 u)
                · intro u hcu huc hhidden
                  exact hstable.2 u (by omega) huc ⟨hhidden.unbound, hhidden.unquantified.2,
                    resolution_env_tail _ _ _ _ _ _ hhidden.absentEnv, hhidden.absentType⟩
              have hvalue := ihv _ _ _ _ _ _ _ _ htri hs he hp hto_v hfut_v hrecv
              have hbody := ihb _ _ _ _ _ _ _ _ htriv hwsvb henvb hpb hfuture hfut_b h
              change HasTypeHM (Env.econs x (Scheme.mk_scheme keys (resolve (resolve wtv wsv) target))
                (env_resolve e target)) body (resolve t target) at hbody
              rw [← reresolve wtv wsv target hto_v htriv] at hbody
              refine HasTypeHM.ty_let _ _ _ _ _ _ _ hvalue hbody ?_
              intro u hu
              obtain ⟨_, htarget_stable, hhidden⟩ := hgen_hidden u hu
              have hub := htarget_stable.1 hhidden.unbound
              have hocc := ((mem_generalization_keys e wtv wsv u).mp hu).1
              have hocc' := occurs_resolve_survives _ target u hocc hub
              rw [← reresolve wtv wsv target hto_v htriv] at hocc'
              have hsafe := env_exposure_safe_of_absent u s' e hhidden.unquantified hhidden.absentEnv
              exact ⟨hocc', (hsafe.stable htarget_stable).not_free⟩

/-- Successful Algorithm W inference satisfies Hindley–Milner typing
    with the let-generalization side condition. -/
theorem w_sound_hm (P : List Int) (e : Env) (ex : Expr) (s : Subst) (c : Int)
    (f : Fuel) (t : Tyx) (s' : Subst) (c' : Int)
    (htri : triangular s) (hs : subst_below c s) (he : env_below c e)
    (hkbound : ∀ k, mem_int k P = true → bound_in k s = false)
    (hknum : ∀ k, mem_int k P = true → k < c)
    (hquant : env_quant_in_P P e)
    (henv : ∀ v, mem_int v (env_free_vars e) = true → ∀ k, mem_int k P = true →
      occurs_in k (resolve (Tyx.tvar v) s) = false)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c')) :
    HasTypeHM (env_resolve e s') ex (resolve t s') := by
  exact w_sound_with_extension P e ex s c f t s' c' s' htri hs he ⟨hkbound, hknum, hquant, henv⟩
    (Extends.refl s') ⟨(fun u _ => ResolutionStable.refl u s'),
      (fun u _ _ _ => ResolutionStable.refl u s')⟩ h

/-- Soundness for the original declarative typing judgment. -/
theorem w_sound_full (P : List Int) (e : Env) (ex : Expr) (s : Subst) (c : Int)
    (f : Fuel) (t : Tyx) (s' : Subst) (c' : Int)
    (htri : triangular s) (hs : subst_below c s) (he : env_below c e)
    (hkbound : ∀ k, mem_int k P = true → bound_in k s = false)
    (hknum : ∀ k, mem_int k P = true → k < c)
    (hquant : env_quant_in_P P e)
    (henv : ∀ v, mem_int v (env_free_vars e) = true → ∀ k, mem_int k P = true →
      occurs_in k (resolve (Tyx.tvar v) s) = false)
    (h : w_infer e ex s c f = some (Wresult.mk_wresult t s' c')) :
    HasType (env_resolve e s') ex (resolve t s') :=
  (w_sound_hm P e ex s c f t s' c' htri hs he hkbound hknum hquant henv h).erase

end Unify
