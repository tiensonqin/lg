-- scratch: w_infer_below main induction skeleton, mid-development.
-- the case-tree splitting needs the cases-hrec destructure pattern
-- (see build_renaming_keys) instead of raw split for the nested
-- env_lookup/instantiate matches.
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

/-- THE COUNTER INVARIANT: inference never decreases the counter, and
    every type variable in the output type and substitution stays below
    the output counter — given an environment and substitution bounded by
    the input counter.  This is the separation-style invariant that makes
    the apartness conditions of the commutation kernel hold at every
    instantiation site. -/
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
      · nomatch h
      · rename_i svars body hlook
        split at h
        · rename_i itype next hinst
          injection h with hw
          injection hw with ht hs2 hc2
          subst ht
          subst hs2
          subst hc2
          have hb : below c body := env_lookup_below c e x svars body he hlook
          refine ⟨instantiate_counter_mono svars body c next itype hinst,
            instantiate_below svars body c next itype c hinst hb, ?_⟩
          exact subst_below_mono c next s hs
            (instantiate_counter_mono svars body c next itype hinst)
  | elam x body ih =>
      simp only [w_infer] at h
      split at h
      · nomatch h
      · rename_i wt ws wc hrec
        split at h
        · rename_i hwr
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
          have he' : env_below (c + 1) (Env.econs x (Scheme.mk_scheme [] (Tyx.tvar c)) e) :=
            env_below_cons (c + 1) x (Tyx.tvar c) e hfresh
              (env_below_mono c (c + 1) e he (by omega))
          have hs' : subst_below (c + 1) s := subst_below_mono c (c + 1) s hs (by omega)
          obtain ⟨hle, hwt, hws⟩ := ih _ _ _ _ _ _ _ he' hs' hrec
          refine ⟨by omega, ?_, ?_⟩
          · subst ht
            intro v hv
            simp only [occurs_in, Bool.or_eq_true_iff] at hv
            cases hv with
            | inl hl =>
                have hlist : occurs_in_list v [resolve (Tyx.tvar c) ws] = true := hl
                simp only [occurs_in_list, Bool.or_eq_true_iff] at hlist
                cases hlist with
                | inl hl2 =>
                    have hb1 : below wc (Tyx.tvar c) := by
                      intro v2 hv2
                      simp only [occurs_in] at hv2
                      have : v2 = c := of_decide_eq_true hv2
                      subst this
                      omega
                    exact below_resolve wc (Tyx.tvar c) ws hb1 hws v hl2
                | inr hr2 => simp at hr2
            | inr hr => exact hwt v hr
          · exact hws
  | eapp ef ea ihf iha =>
      sorry
  | elet x bound bbody ihb ihb2 =>
      sorry
