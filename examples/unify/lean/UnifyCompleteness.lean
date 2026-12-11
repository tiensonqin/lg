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


/-- Convert unary generated fuel to a natural number. -/
def fuel_to_nat : Fuel → Nat
  | Fuel.fz => 0
  | Fuel.fs fp => fuel_to_nat fp + 1

/-- Build unary generated fuel from a natural number. -/
def fuel_of_nat : Nat → Fuel
  | 0 => Fuel.fz
  | n + 1 => Fuel.fs (fuel_of_nat n)

theorem fuel_to_nat_of_nat (n : Nat) : fuel_to_nat (fuel_of_nat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fuel_of_nat, fuel_to_nat, ih]

/-- A variable inside an interpreted type has no greater size than the
    interpreted type. The inequality is strict at every proper occurrence. -/
theorem rename_size_of_occurs (theta : Subst) (x : Int) (t : Tyx)
    (hocc : occurs_in x t = true) :
    sizeOf (rename_apply theta (Tyx.tvar x)) ≤ sizeOf (rename_apply theta t) ∧
      (t ≠ Tyx.tvar x → sizeOf (rename_apply theta (Tyx.tvar x)) < sizeOf (rename_apply theta t)) := by
  refine free_vars.induct
    (motive_1 := fun ts => occurs_in_list x ts = true →
      sizeOf (rename_apply theta (Tyx.tvar x)) < sizeOf (rename_apply_list theta ts))
    (motive_2 := fun t => occurs_in x t = true →
      sizeOf (rename_apply theta (Tyx.tvar x)) ≤ sizeOf (rename_apply theta t) ∧
        (t ≠ Tyx.tvar x → sizeOf (rename_apply theta (Tyx.tvar x)) < sizeOf (rename_apply theta t)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hocc
  · intro y h
    have hxy : x = y := of_decide_eq_true h
    subst y
    exact ⟨Nat.le_refl _, fun hne => absurd rfl hne⟩
  · intro e ih h
    have he := (ih h).1
    simp [rename_apply] at *
    omega
  · intro es ih h
    have hes := ih h
    simp [rename_apply] at *
    omega
  · intro args ret iha ihr h
    simp only [occurs_in, Bool.or_eq_true_iff] at h
    simp only [rename_apply, Tyx.tfun.sizeOf_spec]
    cases h with
    | inl ha => have hsize := iha ha; simp only [rename_apply] at hsize; omega
    | inr hr => have hsize := (ihr hr).1; simp only [rename_apply] at hsize; omega
  · intro name args ih h
    have hsize := ih h
    simp only [rename_apply, Tyx.tcon.sizeOf_spec] at hsize ⊢
    omega
  · intro t hvar hlist htuple hfun hcon h
    cases t with
    | tint => nomatch h
    | tbool => nomatch h
    | tstr => nomatch h
    | tunit => nomatch h
    | tvar y => exact absurd rfl (hvar y)
    | tlist y => exact absurd rfl (hlist y)
    | ttuple ys => exact absurd rfl (htuple ys)
    | tfun ys y => exact absurd rfl (hfun ys y)
    | tcon n ys => exact absurd rfl (hcon n ys)
  · intro h
    nomatch h
  · intro hd tl ihd ihtl h
    simp only [occurs_in_list, Bool.or_eq_true_iff] at h
    simp only [rename_apply_list, List.cons.sizeOf_spec]
    cases h with
    | inl hh => have hsize := (ihd hh).1; omega
    | inr ht => have hsize := ihtl ht; omega

private theorem occurs_check_of_solution (theta : Subst) (x : Int) (t : Tyx)
    (hne : t ≠ Tyx.tvar x)
    (hsol : rename_apply theta (Tyx.tvar x) = rename_apply theta t) :
    occurs_in x t = false := by
  cases h : occurs_in x t with
  | false => rfl
  | true =>
      have hsize := (rename_size_of_occurs theta x t h).2 hne
      rw [hsol] at hsize
      omega

private theorem unify_adequate_fuel (n : Nat) :
    (∀ a b s theta, sem_compatible theta s → sem_solution theta a b →
      sizeOf (rename_apply theta a) < n → ∃ s', unify a b s (fuel_of_nat n) = some s') ∧
    (∀ xs ys s theta, sem_compatible theta s →
      rename_apply_list theta xs = rename_apply_list theta ys →
      sizeOf (rename_apply_list theta xs) < n →
      ∃ s', unify_pair_list xs ys s (fuel_of_nat n) = some s') := by
  induction n with
  | zero =>
      constructor <;> (intro _ _ _ _ _ _ hsize; omega)
  | succ n ih =>
      obtain ⟨ih_type, ih_list⟩ := ih
      constructor
      · intro a b s theta hcompatible hsol hsize
        have hresolve := sem_resolve_eq_of_raw theta s hcompatible a b hsol
        by_cases hfast : ty_eq (resolve a s) (resolve b s) = true
        · exact ⟨s, by simp only [fuel_of_nat, unify, hfast, ite_true]⟩
        have hfast' : ty_eq (resolve a s) (resolve b s) = false := by
          cases heq : ty_eq (resolve a s) (resolve b s) with
          | false => rfl
          | true => exact absurd heq hfast
        have solve_left (v : Int) (hv : resolve a s = Tyx.tvar v) :
            ∃ s', unify a b s (fuel_of_nat (n + 1)) = some s' := by
          have hne : resolve b s ≠ Tyx.tvar v := by
            intro h
            rw [hv, h] at hfast'
            simp [ty_eq] at hfast'
          have hsolv := hresolve
          rw [hv] at hsolv
          refine ⟨insert_bottom v (resolve b s) s, ?_⟩
          simp only [fuel_of_nat, unify, hfast', Bool.false_eq_true, ite_false]
          simp only [hv, occurs_check_of_solution theta v (resolve b s) hne hsolv,
            Bool.false_eq_true, ite_false]
        have solve_right (v : Int) (hv : resolve b s = Tyx.tvar v)
            (hnotvar : ∀ x, resolve a s ≠ Tyx.tvar x) :
            ∃ s', unify a b s (fuel_of_nat (n + 1)) = some s' := by
          have hsolv := hresolve.symm
          rw [hv] at hsolv
          have hocc := occurs_check_of_solution theta v (resolve a s) (hnotvar v) hsolv
          refine ⟨insert_bottom v (resolve a s) s, ?_⟩
          simp only [fuel_of_nat, unify, hfast', Bool.false_eq_true, ite_false, hv]
          cases ha : resolve a s
          all_goals first
            | solve | exact False.elim (hnotvar _ ha)
            | (simp only [ha] at hocc; simp only [hocc, ty_eq, Bool.false_eq_true, ite_false])
        have hsize' : sizeOf (rename_apply theta (resolve a s)) < n + 1 := by
          rwa [rename_apply_resolve_of_compatible theta s hcompatible a]
        cases ha : resolve a s <;> cases hb : resolve b s
        all_goals first
          | solve | exact solve_left _ ha
          | solve | exact solve_right _ hb (by intro x hx; rw [ha] at hx; cases hx)
          | skip
        all_goals simp only [ha, hb, rename_apply] at hresolve hsize'
        all_goals first
          | solve | (exfalso; exact Tyx.noConfusion hresolve)
          | solve | (exfalso; rw [ha, hb] at hfast'; simp [ty_eq] at hfast')
          | skip
        case tlist.tlist left right =>
          injection hresolve with hbody
          have hsize_inner : sizeOf (rename_apply theta left) < n := by simp at hsize'; omega
          obtain ⟨out, hout⟩ := ih_type left right s theta hcompatible hbody hsize_inner
          exact ⟨out, by simp only [unify, fuel_of_nat, hfast', Bool.false_eq_true, ite_false]; simp only [ha, hb, hout]⟩
        case ttuple.ttuple left right =>
          injection hresolve with hbody
          have hsize_inner : sizeOf (rename_apply_list theta left) < n := by simp at hsize'; omega
          obtain ⟨out, hout⟩ := ih_list left right s theta hcompatible hbody hsize_inner
          exact ⟨out, by simp only [unify, fuel_of_nat, hfast', Bool.false_eq_true, ite_false]; simp only [ha, hb, hout]⟩
        case tfun.tfun args1 ret1 args2 ret2 =>
          injection hresolve with hargs hret
          simp at hsize'
          obtain ⟨mid, hmid⟩ := ih_list args1 args2 s theta hcompatible hargs (by omega)
          have hcmid := (unify_preserves_sem_compatible (fuel_of_nat n)).2 args1 args2 s mid hmid
            theta hcompatible (sem_resolve_list_eq_of_raw theta s hcompatible args1 args2 hargs)
          obtain ⟨out, hout⟩ := ih_type ret1 ret2 mid theta hcmid hret (by omega)
          exact ⟨out, by simp only [unify, fuel_of_nat, hfast', Bool.false_eq_true, ite_false]; simp only [ha, hb, hmid, hout]⟩
        case tcon.tcon name1 args1 name2 args2 =>
          injection hresolve with hname hargs
          subst name2
          simp at hsize'
          obtain ⟨out, hout⟩ := ih_list args1 args2 s theta hcompatible hargs (by omega)
          exact ⟨out, by
            simp only [unify, fuel_of_nat, hfast', Bool.false_eq_true, ite_false]
            simp [ha, hb, decide_eq_true rfl, ite_true, hout]⟩
      · intro xs ys s theta hcompatible heq hsize
        cases xs with
        | nil =>
            cases ys with
            | nil => exact ⟨s, rfl⟩
            | cons y ys => simp only [rename_apply_list] at heq; nomatch heq
        | cons x xs =>
            cases ys with
            | nil => simp only [rename_apply_list, List.cons_ne_nil] at heq
            | cons y ys =>
                simp only [rename_apply_list] at heq
                injection heq with hhead htail
                simp only [rename_apply_list, List.cons.sizeOf_spec] at hsize
                obtain ⟨mid, hmid⟩ := ih_type x y s theta hcompatible hhead (by omega)
                have hcmid := (unify_preserves_sem_compatible (fuel_of_nat n)).1 x y s mid hmid
                  theta hcompatible (sem_resolve_eq_of_raw theta s hcompatible x y hhead)
                obtain ⟨out, hout⟩ := ih_list xs ys mid theta hcmid htail (by omega)
                exact ⟨out, by simp only [unify_pair_list, fuel_of_nat, hmid, hout]⟩

/-- Every solvable pair succeeds with enough unification fuel. -/
theorem unify_succeeds_with_fuel (a b : Tyx) (s theta : Subst)
    (hcomp : sem_compatible theta s) (hsol : sem_solution theta a b) :
    ∀ n, sizeOf (rename_apply theta a) < n →
      ∃ s', unify a b s (fuel_of_nat n) = some s' :=
  fun n hsize => (unify_adequate_fuel n).1 a b s theta hcomp hsol hsize

/-- Existential-fuel form of sufficient-fuel completeness for unification. -/
theorem unify_succeeds_exists_fuel (a b : Tyx) (s theta : Subst)
    (hcomp : sem_compatible theta s) (hsol : sem_solution theta a b) :
    ∃ f : Fuel, ∃ s' : Subst, unify a b s f = some s' := by
  obtain ⟨s', hs⟩ := unify_succeeds_with_fuel a b s theta hcomp hsol
    (sizeOf (rename_apply theta a) + 1) (Nat.lt_succ_self _)
  exact ⟨fuel_of_nat (sizeOf (rename_apply theta a) + 1), s', hs⟩

/-- Empty-state sufficient-fuel completeness: every finite single-pass
    solution is realized by some generated fuel bound. -/
theorem unify_succeeds_exists_fuel_sn (a b : Tyx) (theta : Subst)
    (hsol : sem_solution theta a b) :
    ∃ f : Fuel, ∃ s' : Subst, unify a b Subst.snil f = some s' :=
  unify_succeeds_exists_fuel a b Subst.snil theta (sem_compatible_sn theta) hsol




theorem unify_fuel_mono (f : Fuel) :
    (∀ a b s s' g, fuel_to_nat f ≤ fuel_to_nat g →
      unify a b s f = some s' → unify a b s g = some s') ∧
    (∀ xs ys s s' g, fuel_to_nat f ≤ fuel_to_nat g →
      unify_pair_list xs ys s f = some s' → unify_pair_list xs ys s g = some s') := by
  induction f with
  | fz =>
      constructor
      · intro a b s s' g _ h
        simp [unify] at h
      · intro xs ys s s' g _ h
        simp [unify_pair_list] at h
  | fs fp ih =>
      obtain ⟨ihu, ihp⟩ := ih
      constructor
      · intro a b s s' g hle h
        cases g with
        | fz =>
            have hle' : fuel_to_nat fp + 1 ≤ 0 := by simpa [fuel_to_nat] using hle
            omega
        | fs gp =>
            have hle' : fuel_to_nat fp ≤ fuel_to_nat gp := by
              simp [fuel_to_nat] at hle
              omega
            simp only [unify] at h ⊢
            split at h
            · rename_i heq
              injection h with hs
              subst hs
              simp [heq]
            · rename_i hne
              have hfalse : ty_eq (resolve a s) (resolve b s) = false := Bool.not_eq_true _ ▸ hne
              simp [hfalse]
              split at h
              · rename_i x hra
                split at h
                · rename_i hocc
                  nomatch h
                · rename_i hocc
                  have hoccfalse : occurs_in x (resolve b s) = false := Bool.not_eq_true _ ▸ hocc
                  simpa [hoccfalse] using h
              · rename_i hnotvar
                split at h
                · rename_i x hrb
                  split at h
                  · rename_i hocc
                    nomatch h
                  · rename_i hocc
                    have hoccfalse : occurs_in x (resolve a s) = false := Bool.not_eq_true _ ▸ hocc
                    simpa [hoccfalse] using h
                · split at h
                  · rename_i ea hra
                    split at h
                    · rename_i eb hrb
                      exact ihu ea eb s s' gp hle' h
                    · nomatch h
                  · rename_i xa hra
                    split at h
                    · rename_i xb hrb
                      exact ihp xa xb s s' gp hle' h
                    · nomatch h
                  · rename_i aa ra2 hra
                    split at h
                    · rename_i ab rb2 hrb
                      split at h
                      · rename_i ov hpair
                        have hpairbig := ihp aa ab s ov gp hle' hpair
                        simp only [hpairbig]
                        exact ihu ra2 rb2 ov s' gp hle' h
                      · nomatch h
                    · nomatch h
                  · rename_i na xa hra
                    split at h
                    · rename_i nb xb hrb
                      split at h
                      · rename_i hname
                        have hn : na = nb := of_decide_eq_true hname
                        simp [hn]
                        exact ihp xa xb s s' gp hle' h
                      · nomatch h
                    · nomatch h
                  · nomatch h
      · intro xs ys s s' g hle h
        cases g with
        | fz =>
            have hle' : fuel_to_nat fp + 1 ≤ 0 := by simpa [fuel_to_nat] using hle
            omega
        | fs gp =>
            have hle' : fuel_to_nat fp ≤ fuel_to_nat gp := by
              simp [fuel_to_nat] at hle
              omega
            simp only [unify_pair_list] at h ⊢
            split at h
            · split at h
              · injection h with hs
                subst hs
                rfl
              · nomatch h
            · rename_i hx tx
              split at h
              · nomatch h
              · rename_i hy ty
                split at h
                · rename_i ov hhead
                  have hheadbig := ihu hx hy s ov gp hle' hhead
                  simp only [hheadbig]
                  exact ihp tx ty ov s' gp hle' h
                · nomatch h

/-- Pointwise form of fuel monotonicity for `unify`. -/
theorem unify_fuel_mono_type (f g : Fuel) (a b : Tyx) (s s' : Subst)
    (hle : fuel_to_nat f ≤ fuel_to_nat g)
    (h : unify a b s f = some s') : unify a b s g = some s' :=
  (unify_fuel_mono f).1 a b s s' g hle h

/-- Pointwise form of fuel monotonicity for `unify_pair_list`. -/
theorem unify_pair_list_fuel_mono (f g : Fuel) (xs ys : List Tyx) (s s' : Subst)
    (hle : fuel_to_nat f ≤ fuel_to_nat g)
    (h : unify_pair_list xs ys s f = some s') :
    unify_pair_list xs ys s g = some s' :=
  (unify_fuel_mono f).2 xs ys s s' g hle h


theorem w_infer_fuel_mono (e : Env) (ex : Expr) (s : Subst) (c : Int) (f g : Fuel)
    (hle : fuel_to_nat f ≤ fuel_to_nat g) (wr : Wresult)
    (h : w_infer e ex s c f = some wr) :
    w_infer e ex s c g = some wr := by
  induction ex generalizing e s c f g wr with
  | eint n => simpa [w_infer] using h
  | evar x => simpa [w_infer] using h
  | elam x body ih =>
      simp only [w_infer] at h ⊢
      cases hrec : w_infer (Env.econs x (mono_scheme (Tyx.tvar c)) e) body s (c + 1) f with
      | none => rw [hrec] at h; nomatch h
      | some wrb =>
          rw [hrec] at h
          have hrecg := ih (Env.econs x (mono_scheme (Tyx.tvar c)) e) s (c + 1) f g hle wrb hrec
          rw [hrecg]
          cases wrb with
          | mk_wresult wt ws wc =>
              simp only [] at h ⊢
              exact h
  | eapp ef ea ihf iha =>
      simp only [w_infer] at h ⊢
      cases hrecf : w_infer e ef s c f with
      | none => rw [hrecf] at h; nomatch h
      | some wrf =>
          rw [hrecf] at h
          have hrecfg := ihf e s c f g hle wrf hrecf
          rw [hrecfg]
          cases wrf with
          | mk_wresult wtf wsf wcf =>
              simp only [] at h ⊢
              cases hreca : w_infer e ea wsf wcf f with
              | none => rw [hreca] at h; nomatch h
              | some wra =>
                  rw [hreca] at h
                  have hreag := iha e wsf wcf f g hle wra hreca
                  rw [hreag]
                  cases wra with
                  | mk_wresult wta wsa wca =>
                      simp only [] at h ⊢
                      cases hu : unify wtf (Tyx.tfun [wta] (Tyx.tvar wca)) wsa f with
                      | none => rw [hu] at h; nomatch h
                      | some fs2 =>
                          rw [hu] at h
                          have hug := unify_fuel_mono_type f g wtf (Tyx.tfun [wta] (Tyx.tvar wca)) wsa fs2 hle hu
                          rw [hug]
                          simp only []
                          exact h
  | elet x bound bbody ihb ihb2 =>
      simp only [w_infer] at h ⊢
      cases hrecv : w_infer e bound s c f with
      | none => rw [hrecv] at h; nomatch h
      | some wrv =>
          rw [hrecv] at h
          have hrevg := ihb e s c f g hle wrv hrecv
          rw [hrevg]
          cases wrv with
          | mk_wresult wtv wsv wcv =>
              simp only [] at h ⊢
              let keys := generalization_keys e wtv wsv
              let bodyEnv := Env.econs x (Scheme.mk_scheme keys (resolve wtv wsv)) e
              change w_infer bodyEnv bbody wsv wcv f = some wr at h
              have hbodyf := ihb2 bodyEnv wsv wcv f g hle wr h
              exact hbodyf

/-- Fuel monotonicity for successful `w_infer`: a successful run at smaller
    fuel is reproduced unchanged at every larger fuel.  The proof is by
    induction on the expression; the only fuel consumer is `unify`, whose
    monotonicity was proved above. -/
theorem w_infer_fuel_mono_type (e : Env) (ex : Expr) (s : Subst) (c : Int)
    (f g : Fuel) (hle : fuel_to_nat f ≤ fuel_to_nat g) (wr : Wresult)
    (h : w_infer e ex s c f = some wr) :
    w_infer e ex s c g = some wr :=
  w_infer_fuel_mono e ex s c f g hle wr h

end Unify
