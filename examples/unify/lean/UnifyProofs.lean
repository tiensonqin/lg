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

end Unify
