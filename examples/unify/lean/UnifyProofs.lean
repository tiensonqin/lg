/- UnifyProofs.lean — soundness layer for the pure unification model.

   Theorems quantify over successful runs at any fuel level: production
   termination means some fuel suffices, so properties of successful
   fuelled runs transfer to the production implementation (an imperative
   refinement of this model). -/

namespace Unify

/-- applying the empty substitution is the identity, at any fuel level.
    Uses the mutual eliminator with the substitution fixed to snil. -/
theorem apply_subst_sn (t : Tyx) (f : Fuel) : apply_subst t Subst.snil f = t := by
  apply apply_subst.induct Subst.snil
    (motive1 := fun ts f => apply_list ts Subst.snil f = ts)
    (motive2 := fun t f => apply_subst t Subst.snil f = t)
  · intro f; simp only [apply_list]
  · intro f h t ih2 ih1
    simp only [apply_list]
    rw [ih2, ih1]
  · intro t; simp only [apply_subst]
  · intro fp id2 ov hsome _
    have : subst_lookup id2 Subst.snil = none := rfl
    rw [this] at hsome
    nomatch hsome
  · intro fp id2 hnone
    simp only [apply_subst, subst_lookup]
  · intro fp e ih
    simp only [apply_subst]
    rw [ih]
  · intro fp es ih
    simp only [apply_subst]
    rw [ih]
  · intro fp args ret iha ihr
    simp only [apply_subst]
    rw [iha, ihr]
  · intro fp n xs ih
    simp only [apply_subst]
    rw [ih]
  · intro t fp hvar hlist htuple hfun hcon
    match t with
    | Tyx.tint => simp only [apply_subst]
    | Tyx.tbool => simp only [apply_subst]
    | Tyx.tstr => simp only [apply_subst]
    | Tyx.tunit => simp only [apply_subst]
    | Tyx.tvar id2 => exact absurd rfl (hvar id2)
    | Tyx.tlist e => exact absurd rfl (hlist e)
    | Tyx.ttuple es => exact absurd rfl (htuple es)
    | Tyx.tfun args ret => exact absurd rfl (hfun args ret)
    | Tyx.tcon n xs => exact absurd rfl (hcon n xs)

end Unify
