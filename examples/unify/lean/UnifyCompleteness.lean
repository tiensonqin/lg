/- UnifyCompleteness.lean — most-general-unifier and fuel-completeness layer.

   This file is intentionally separate from the soundness development.  It
   interprets finite substitutions semantically through the single-pass
   generated `rename_apply` function, while interpreting the chronological
   unifier state through `resolve`. -/

namespace Unify

/-- A finite substitution θ is compatible with a chronological substitution
    state s when collapsing any variable chain in s and then applying θ is
    the same as applying θ directly.  This is the semantic form of “θ
    respects every binding in s”. -/
def sem_compatible (θ s : Subst) : Prop :=
  ∀ x, rename_apply θ (resolve (Tyx.tvar x) s) = rename_apply θ (Tyx.tvar x)

/-- The empty state is compatible with every finite substitution. -/
theorem sem_compatible_sn (θ : Subst) : sem_compatible θ Subst.snil := by
  intro x
  rw [resolve_sn]

/-- Compatibility lifts from variables to every type. -/
theorem rename_apply_resolve_of_compatible (θ s : Subst)
    (hcomp : sem_compatible θ s) (t : Tyx) :
    rename_apply θ (resolve t s) = rename_apply θ t := by
  refine rename_apply.induct θ
    (motive_1 := fun ts => rename_apply_list θ (resolve_list ts s) = rename_apply_list θ ts)
    (motive_2 := fun t2 => rename_apply θ (resolve t2 s) = rename_apply θ t2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x ov hlook
    exact hcomp x
  · intro x hlook
    exact hcomp x
  · intro e ih
    simp only [resolve, rename_apply, ih]
  · intro es ih
    simp only [resolve, rename_apply, ih]
  · intro args ret iha ihr
    simp only [resolve, rename_apply, iha, ihr]
  · intro n xs ih
    simp only [resolve, rename_apply, ih]
  · intro t2 hvar hlist htuple hfun hcon
    cases t2 with
    | tint => simp only [resolve, rename_apply]
    | tbool => simp only [resolve, rename_apply]
    | tstr => simp only [resolve, rename_apply]
    | tunit => simp only [resolve, rename_apply]
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)
  · simp only [resolve_list, rename_apply_list]
  · intro hd tl ihd ihtl
    simp only [resolve_list, rename_apply_list, ihd, ihtl]

/-- Compatibility lifts pointwise to lists of types. -/
theorem rename_apply_resolve_list_of_compatible (θ s : Subst)
    (hcomp : sem_compatible θ s) (ts : List Tyx) :
    rename_apply_list θ (resolve_list ts s) = rename_apply_list θ ts := by
  induction ts with
  | nil => simp only [resolve_list, rename_apply_list]
  | cons hd tl ih =>
      simp only [resolve_list, rename_apply_list,
        rename_apply_resolve_of_compatible θ s hcomp hd, ih]

/-- Compatibility with a singleton binding is exactly the semantic equation
    between the key and the bound type. -/
theorem sem_compatible_singleton (θ : Subst) (id : Int) (ty : Tyx)
    (h : rename_apply θ ty = rename_apply θ (Tyx.tvar id)) :
    sem_compatible θ (Subst.scons id ty Subst.snil) := by
  intro x
  by_cases hx : x = id
  · subst hx
    simp only [resolve]
    rw [resolve_sn]
    exact h
  · rw [resolve_tvar_skip x id ty Subst.snil hx, resolve_sn]

/-- Extending a compatible state by a semantically justified binding keeps
    compatibility.  This is the finite-substitution form of chronological
    composition by re-resolution. -/
theorem sem_compatible_insert (θ s : Subst) (id : Int) (ty : Tyx)
    (hcomp : sem_compatible θ s)
    (hnew : rename_apply θ ty = rename_apply θ (Tyx.tvar id)) :
    sem_compatible θ (insert_bottom id ty s) := by
  intro x
  rw [resolve_compose]
  have hsingle := sem_compatible_singleton θ id ty hnew
  rw [rename_apply_resolve_of_compatible θ _ hsingle (resolve (Tyx.tvar x) s)]
  exact hcomp x


/-- Raw semantic equality implies interpreted equality in every compatible
    state. -/
theorem sem_resolve_eq_of_raw (θ s : Subst) (hcomp : sem_compatible θ s)
    (a b : Tyx)
    (hraw : rename_apply θ a = rename_apply θ b) :
    rename_apply θ (resolve a s) = rename_apply θ (resolve b s) := by
  rw [rename_apply_resolve_of_compatible θ s hcomp a,
    rename_apply_resolve_of_compatible θ s hcomp b]
  exact hraw

/-- List form of raw-to-interpreted semantic equality. -/
theorem sem_resolve_list_eq_of_raw (θ s : Subst) (hcomp : sem_compatible θ s)
    (xs ys : List Tyx)
    (hraw : rename_apply_list θ xs = rename_apply_list θ ys) :
    rename_apply_list θ (resolve_list xs s) = rename_apply_list θ (resolve_list ys s) := by
  rw [rename_apply_resolve_list_of_compatible θ s hcomp xs,
    rename_apply_resolve_list_of_compatible θ s hcomp ys]
  exact hraw

/-- Interpreted equality in a compatible state collapses to raw semantic
    equality. -/
theorem raw_eq_of_sem_resolve (θ s : Subst) (hcomp : sem_compatible θ s)
    (a b : Tyx)
    (hsem : rename_apply θ (resolve a s) = rename_apply θ (resolve b s)) :
    rename_apply θ a = rename_apply θ b := by
  rw [← rename_apply_resolve_of_compatible θ s hcomp a,
    ← rename_apply_resolve_of_compatible θ s hcomp b]
  exact hsem

/-- List form of interpreted-to-raw semantic equality. -/
theorem raw_list_eq_of_sem_resolve (θ s : Subst) (hcomp : sem_compatible θ s)
    (xs ys : List Tyx)
    (hsem : rename_apply_list θ (resolve_list xs s) = rename_apply_list θ (resolve_list ys s)) :
    rename_apply_list θ xs = rename_apply_list θ ys := by
  rw [← rename_apply_resolve_list_of_compatible θ s hcomp xs,
    ← rename_apply_resolve_list_of_compatible θ s hcomp ys]
  exact hsem

/-- Successful unification preserves semantic compatibility.  The recursive
    shape is exactly the generated algorithm's shape; interpreted subterm
    equalities are transported by compatibility rather than by syntactic
    size reasoning. -/
theorem unify_preserves_sem_compatible (f : Fuel) :
    (∀ a b s s', unify a b s f = some s' → ∀ θ,
      sem_compatible θ s →
      rename_apply θ (resolve a s) = rename_apply θ (resolve b s) →
      sem_compatible θ s') ∧
    (∀ xs ys s s', unify_pair_list xs ys s f = some s' → ∀ θ,
      sem_compatible θ s →
      rename_apply_list θ (resolve_list xs s) = rename_apply_list θ (resolve_list ys s) →
      sem_compatible θ s') := by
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
      · intro a b s s' h θ hcomp hsem
        simp only [unify] at h
        split at h
        · injection h with hs
          subst hs
          exact hcomp
        · split at h
          · rename_i x bt hra
            split at h
            · nomatch h
            · rename_i hocc
              injection h with hs
              subst hs
              rw [hra] at hsem
              exact sem_compatible_insert θ s bt (resolve b s) hcomp hsem.symm
          · rename_i hnotvar
            split at h
            · rename_i x bt hrb
              split at h
              · nomatch h
              · rename_i hocc
                injection h with hs
                subst hs
                rw [hrb] at hsem
                exact sem_compatible_insert θ s bt (resolve a s) hcomp hsem
            · split at h
              · rename_i ea hra
                split at h
                · rename_i eb hrb
                  rw [hra, hrb] at hsem
                  simp only [rename_apply] at hsem
                  injection hsem with hchild
                  exact ihu ea eb s s' h θ hcomp
                    (sem_resolve_eq_of_raw θ s hcomp ea eb hchild)
                · nomatch h
              · rename_i xa hra
                split at h
                · rename_i xb hrb
                  rw [hra, hrb] at hsem
                  simp only [rename_apply] at hsem
                  injection hsem with hchildren
                  exact ihp xa xb s s' h θ hcomp
                    (sem_resolve_list_eq_of_raw θ s hcomp xa xb hchildren)
                · nomatch h
              · rename_i aa ra2 hra
                split at h
                · rename_i ab rb2 hrb
                  rw [hra, hrb] at hsem
                  simp only [rename_apply] at hsem
                  injection hsem with hargs hret
                  split at h
                  · rename_i ov hpair
                    have hcompov : sem_compatible θ ov :=
                      ihp aa ab s ov hpair θ hcomp
                        (sem_resolve_list_eq_of_raw θ s hcomp aa ab hargs)
                    exact ihu ra2 rb2 ov s' h θ hcompov
                      (sem_resolve_eq_of_raw θ ov hcompov ra2 rb2 hret)
                  · nomatch h
                · nomatch h
              · rename_i na xa hra
                split at h
                · rename_i nb xb hrb
                  split at h
                  · rw [hra, hrb] at hsem
                    simp only [rename_apply] at hsem
                    injection hsem with hname hchildren
                    exact ihp xa xb s s' h θ hcomp
                      (sem_resolve_list_eq_of_raw θ s hcomp xa xb hchildren)
                  · nomatch h
                · nomatch h
              · nomatch h
      · intro xs ys s s' h θ hcomp hsem
        simp only [unify_pair_list] at h
        cases xs with
        | nil =>
            cases ys with
            | nil =>
                injection h with hs
                subst hs
                exact hcomp
            | cons hy ty => nomatch h
        | cons hx tx =>
            cases ys with
            | nil => nomatch h
            | cons hy ty =>
                change (match unify hx hy s fp with
                  | some ov => unify_pair_list tx ty ov fp
                  | none => none) = some s' at h
                cases hhead : unify hx hy s fp with
                | none =>
                    rw [hhead] at h
                    nomatch h
                | some ov =>
                    rw [hhead] at h
                    simp only [resolve_list, rename_apply_list] at hsem
                    injection hsem with hheadraw htailraw
                    have hcompov : sem_compatible θ ov :=
                      ihu hx hy s ov hhead θ hcomp
                        hheadraw
                    exact ihp tx ty ov s' h θ hcompov
                      (sem_resolve_list_eq_of_raw θ ov hcompov tx ty
                  (raw_list_eq_of_sem_resolve θ s hcomp tx ty htailraw))


/-- A solution in single-pass substitution semantics: θ makes the two input
    types syntactically equal after one finite parallel substitution step. -/
def sem_solution (θ : Subst) (a b : Tyx) : Prop :=
  rename_apply θ a = rename_apply θ b

/-- General successful-unifier factorization over an already compatible
    chronological state.  The factor is finite: it is the candidate solution
    substitution itself. -/
theorem unify_factors_solution_ext (f : Fuel) (a b : Tyx) (s s' θ : Subst)
    (hcomp : sem_compatible θ s)
    (hsol : rename_apply θ (resolve a s) = rename_apply θ (resolve b s))
    (h : unify a b s f = some s') :
    ∃ φ : Subst, ∀ t : Tyx,
      rename_apply φ (resolve t s') = rename_apply θ t := by
  have hcomp' := (unify_preserves_sem_compatible f).1 a b s s' h θ hcomp hsol
  exact ⟨θ, fun t => rename_apply_resolve_of_compatible θ s' hcomp' t⟩

/-- List form of general successful-unifier factorization. -/
theorem unify_pair_list_factors_solution_ext (f : Fuel) (xs ys : List Tyx)
    (s s' θ : Subst)
    (hcomp : sem_compatible θ s)
    (hsol : rename_apply_list θ (resolve_list xs s) =
      rename_apply_list θ (resolve_list ys s))
    (h : unify_pair_list xs ys s f = some s') :
    ∃ φ : Subst, ∀ t : Tyx,
      rename_apply φ (resolve t s') = rename_apply θ t := by
  have hcomp' := (unify_preserves_sem_compatible f).2 xs ys s s' h θ hcomp hsol
  exact ⟨θ, fun t => rename_apply_resolve_of_compatible θ s' hcomp' t⟩

/-- Most-general-unifier factorization for a run from the empty substitution:
    every finite single-pass solution factors through the successful output.
    Composition is literal — first collapse with the chronological output
    substitution, then apply the finite factor substitution. -/
theorem unify_factors_solution_sn (f : Fuel) (a b : Tyx) (s' θ : Subst)
    (hsol : sem_solution θ a b)
    (h : unify a b Subst.snil f = some s') :
    ∃ φ : Subst, ∀ t : Tyx,
      rename_apply φ (resolve t s') = rename_apply θ t := by
  apply unify_factors_solution_ext f a b Subst.snil s' θ (sem_compatible_sn θ) _ h
  rwa [resolve_sn a, resolve_sn b]

/-- The successful output is itself a unifier in chronological-resolution
    semantics.  This is the existing soundness fact restated beside the
    factorization theorem for a complete MGU boundary. -/
theorem unify_successful_output_unifies (f : Fuel) (a b : Tyx) (s s' : Subst)
    (htri : triangular s) (h : unify a b s f = some s') :
    resolve a s' = resolve b s' :=
  (unify_sound f).1 a b s s' htri h

end Unify
