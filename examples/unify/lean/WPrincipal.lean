namespace Unify

/-! ### restricting a semantic instance to the occurring variables -/

/-- A substitution assigning every listed key its image under `θ`.  Only the
    listed keys can be bound, which is exactly the side condition of `InstOf`. -/
def restrict_subst (θ : Subst) : List Int → Subst
  | [] => Subst.snil
  | v :: vs => Subst.scons v (rename_apply θ (Tyx.tvar v)) (restrict_subst θ vs)

theorem bound_in_restrict_subst (θ : Subst) (keys : List Int) (k : Int)
    (h : bound_in k (restrict_subst θ keys) = true) :
    mem_int k keys = true := by
  induction keys with
  | nil => simp [restrict_subst, bound_in] at h
  | cons v vs ih =>
      simp only [restrict_subst, bound_in, Bool.or_eq_true_iff] at h
      simp only [mem_int, Bool.or_eq_true_iff]
      cases h with
      | inl hv =>
          have hvk : k = v := of_decide_eq_true hv
          exact Or.inl (decide_eq_true hvk.symm)
      | inr ht => exact Or.inr (ih ht)

theorem subst_lookup_restrict_subst (θ : Subst) (v : Int) (vs : List Int)
    (h : mem_int v vs = true) :
    subst_lookup v (restrict_subst θ vs) =
      some (rename_apply θ (Tyx.tvar v)) := by
  induction vs with
  | nil => simp [mem_int] at h
  | cons u us ih =>
      simp only [restrict_subst, subst_lookup]
      simp only [mem_int, Bool.or_eq_true_iff] at h
      split
      · rename_i hu
        have huv : u = v := of_decide_eq_true hu
        rw [huv]
      · rename_i hne
        have hmem : mem_int v us = true := by
          cases h with
          | inl hd =>
              have huu : u = v := of_decide_eq_true hd
              subst huu
              simp at hne
          | inr ht => exact ht
        exact ih hmem

theorem rename_apply_restrict_subst_tvar (θ : Subst) (B : Tyx) (v : Int)
    (hv : occurs_in v B = true) :
    rename_apply (restrict_subst θ (free_vars B)) (Tyx.tvar v) =
      rename_apply θ (Tyx.tvar v) := by
  have hmem : mem_int v (free_vars B) = true := mem_free_vars_of_occurs B v hv
  conv => lhs
  rw [rename_apply, subst_lookup_restrict_subst θ v (free_vars B) hmem]

theorem rename_apply_restrict_subst (θ : Subst) (B : Tyx) :
    rename_apply (restrict_subst θ (free_vars B)) B = rename_apply θ B := by
  apply rename_apply_agrees_on
  intro v hv
  exact rename_apply_restrict_subst_tvar θ B v hv

/-- A semantic instance is an `InstOf` instance of the scheme quantifying all
    free variables of the target type. -/
theorem instof_free_vars_of_semantic_instance (θ : Subst) (B t : Tyx)
    (h : rename_apply θ B = t) :
    InstOf (free_vars B) B t := by
  refine ⟨restrict_subst θ (free_vars B), ?_, ?_⟩
  · intro k hk
    exact bound_in_restrict_subst θ (free_vars B) k hk
  · rw [rename_apply_restrict_subst, h]

/-! ### completeness of Algorithm W -/

/-- Completeness of Algorithm W relative to a covered declarative
environment.  Every `HasTypeHM` derivation is realized by a successful
`w_infer` run whose interpreted result type is the candidate type under a
candidate assignment preserving the model of the chronological substitution.
The protected-variable invariant is threaded through the derivation so the
let-generalization bridge has the required quantifier unboundness. -/
theorem w_infer_complete_hm {e ce : Env} {ex : Expr} {s : Subst} {c : Int}
    {θ : Subst} {P : List Int} {tc : Tyx}
    (hp : ProtectedEnv P e s c) (htri : triangular s)
    (hs : subst_below c s) (he : env_below c e)
    (hcov : EnvCover θ e ce) (hmodel : models_subst θ s)
    (ht : HasTypeHM ce ex tc) :
    ∃ f t s' c' θ',
      w_infer e ex s c f = some (Wresult.mk_wresult t s' c') ∧
      rename_apply θ' (resolve t s') = tc ∧
      models_subst θ' s' ∧
      (∀ v, v < c →
        rename_apply θ' (Tyx.tvar v) = rename_apply θ (Tyx.tvar v)) := by
  induction ht generalizing e s c θ P with
  | ty_int e' n =>
      refine ⟨Fuel.fz, Tyx.tint, s, c, θ, ?_, ?_, hmodel, fun _ _ => rfl⟩
      · simp [w_infer]
      · simp [resolve, rename_apply]
  | ty_var e' x csvars cbody tc' hlook hinst =>
      obtain ⟨svars, body, hraw, hsch⟩ := env_cover_lookup hcov hlook
      have hb : below c body := env_lookup_below c e x svars body he hraw
      cases hbuild : build_renaming svars c with
      | mk_renaming rs rn =>
          have hinst' : instantiate (Scheme.mk_scheme svars body) c =
              Inst_result.mk_inst (rename_apply rs body) rn := by
            simp [instantiate, hbuild]
          obtain ⟨θ', hθ', hmod', hagree'⟩ :=
            instantiate_covered_instance svars body csvars cbody tc'
              (rename_apply rs body) c rn rs θ s
              hbuild hinst' hb hsch hinst hs hmodel
          refine ⟨Fuel.fz, rename_apply rs body, s, rn, θ', ?_, ?_,
            hmod', hagree'⟩
          · simp [w_infer, hraw, hbuild, instantiate]
          · rw [rename_apply_resolve_of_model θ' s hmod' (rename_apply rs body),
              hθ']
  | ty_lam e' x body a b hh ih =>
      have hsch_lam : scheme_cover (Subst.scons c a θ) [] (Tyx.tvar c) [] a :=
        scheme_cover_mono_tvar θ c a
      have hcov_base : EnvCover (Subst.scons c a θ) e e' :=
        env_cover_agree_below hcov he (fun v hv => by
          have hlook : subst_lookup v (Subst.scons c a θ) = subst_lookup v θ :=
            subst_lookup_cons_ne c v a θ (by omega)
          simp only [rename_apply, hlook])
      have hcov' : EnvCover (Subst.scons c a θ)
          (Env.econs x (mono_scheme (Tyx.tvar c)) e)
          (Env.econs x (Scheme.mk_scheme [] a) e') :=
        EnvCover.econs hsch_lam hcov_base
      have hmodel' : models_subst (Subst.scons c a θ) s :=
        models_subst_cons_fresh θ s c a c hs (Int.le_refl c) hmodel
      have hs' : subst_below (c + 1) s :=
        subst_below_mono c (c + 1) s hs (by omega)
      have he' : env_below (c + 1)
          (Env.econs x (mono_scheme (Tyx.tvar c)) e) := by
        have hmono : env_below (c + 1) e :=
          env_below_mono c (c + 1) e he (by omega)
        refine ⟨?_, hmono⟩
        intro v hv
        have hvc : v = c := of_decide_eq_true hv
        omega
      have hp' : ProtectedEnv P
          (Env.econs x (mono_scheme (Tyx.tvar c)) e) s (c + 1) :=
        hp.lambda hs x
      obtain ⟨f', wt, ws, wc, θ', hwb, htb, hmod', hagree'⟩ :=
        ih hp' htri hs' he' hcov' hmodel'
      have htri_ws : triangular ws :=
        w_infer_triangular _ body s (c + 1) f' wt ws wc htri hwb
      have hres : resolve (Tyx.tfun [resolve (Tyx.tvar c) ws] wt) ws =
          Tyx.tfun [resolve (Tyx.tvar c) ws] (resolve wt ws) := by
        simp only [resolve, resolve_list]
        rw [resolve_idem (Tyx.tvar c) ws htri_ws]
      have hp_ty : rename_apply θ' (resolve (Tyx.tvar c) ws) = a := by
        rw [rename_apply_resolve_of_model θ' ws hmod' (Tyx.tvar c)]
        have hag : rename_apply θ' (Tyx.tvar c) =
            rename_apply (Subst.scons c a θ) (Tyx.tvar c) :=
          hagree' c (by omega)
        rw [hag]
        simp [rename_apply, subst_lookup]
      refine ⟨f', Tyx.tfun [resolve (Tyx.tvar c) ws] wt, ws, wc, θ',
        ?_, ?_, hmod', ?_⟩
      · simp [w_infer, hwb]
      · rw [hres]
        simp only [rename_apply, rename_apply_list, hp_ty, htb]
      · intro v hv
        have h1 := hagree' v (by omega)
        have h2 : rename_apply (Subst.scons c a θ) (Tyx.tvar v) =
            rename_apply θ (Tyx.tvar v) := by
          simp only [rename_apply]
          rw [subst_lookup_cons_ne c v a θ (by omega)]
        exact h1.trans h2
  | ty_app e' f a ta tb hf ha ihf iha =>
      obtain ⟨f1, wtf, wsf, wcf, θf, hwf, htyf, hmodf, hagreef⟩ :=
        ihf hp htri hs he hcov hmodel
      have hb_f := w_infer_below e f s c f1 wtf wsf wcf he hs hwf
      obtain ⟨hcwcf, hwtfb, hwsfb⟩ := hb_f
      have htri_wsf : triangular wsf :=
        w_infer_triangular e f s c f1 wtf wsf wcf htri hwf
      have he_wcf : env_below wcf e := env_below_mono c wcf e he hcwcf
      have hcov_f : EnvCover θf e e' :=
        env_cover_agree_below hcov he (fun v hv => (hagreef v hv).symm)
      obtain ⟨hpf, _, _⟩ := hp.infer htri hs he hwf
      obtain ⟨f2, wta, wsa, wca, θa, hwa, htya, hmoda, hagreea⟩ :=
        iha hpf htri_wsf hwsfb he_wcf hcov_f hmodf
      have hb_a := w_infer_below e a wsf wcf f2 wta wsa wca he_wcf hwsfb hwa
      obtain ⟨hcwca, hwtab, hwsab⟩ := hb_a
      have hmod_u_wsa : models_subst (Subst.scons wca tb θa) wsa :=
        models_subst_cons_fresh θa wsa wca tb wca hwsab (by omega) hmoda
      have hL : rename_apply (Subst.scons wca tb θa) (resolve wtf wsa) =
          Tyx.tfun [ta] tb := by
        have hext : Extends wsa wsf :=
          w_infer_extends e a wsf wcf f2 wta wsa wca htri_wsf hwa
        have hrr := reresolve wtf wsf wsa hext htri_wsf
        rw [hrr, rename_apply_resolve_of_model _ wsa hmod_u_wsa
          (resolve wtf wsf)]
        have hbv : below wcf (resolve wtf wsf) :=
          below_resolve wcf wtf wsf hwtfb hwsfb
        have hEq : rename_apply (Subst.scons wca tb θa) (resolve wtf wsf) =
            rename_apply θf (resolve wtf wsf) :=
          rename_apply_agrees_on _ _ _ (fun v hv => by
            have hvlt : v < wcf := hbv v hv
            have hne : wca ≠ v := by omega
            have h1 : rename_apply (Subst.scons wca tb θa) (Tyx.tvar v) =
                rename_apply θa (Tyx.tvar v) := by
              simp only [rename_apply]
              rw [subst_lookup_cons_ne wca v tb θa hne]
            have h2 := hagreea v hvlt
            exact h1.trans h2)
        rw [hEq, htyf]
      have hR : rename_apply (Subst.scons wca tb θa)
            (resolve (Tyx.tfun [wta] (Tyx.tvar wca)) wsa) =
          Tyx.tfun [ta] tb := by
        have hres2 : resolve (Tyx.tfun [wta] (Tyx.tvar wca)) wsa =
            Tyx.tfun [resolve wta wsa] (resolve (Tyx.tvar wca) wsa) := by
          simp [resolve, resolve_list]
        rw [hres2]
        simp only [rename_apply, rename_apply_list]
        have hc1 : rename_apply (Subst.scons wca tb θa) (resolve wta wsa) =
            ta := by
          rw [rename_apply_resolve_of_model _ wsa hmod_u_wsa wta]
          have hEq : rename_apply (Subst.scons wca tb θa) wta =
              rename_apply θa wta :=
            rename_apply_agrees_on _ _ _ (fun v hv => by
              have hvlt : v < wca := hwtab v hv
              have hne : wca ≠ v := by omega
              simp only [rename_apply]
              rw [subst_lookup_cons_ne wca v tb θa hne])
          rw [hEq, ← rename_apply_resolve_of_model θa wsa hmoda wta, htya]
        have hc2 : rename_apply (Subst.scons wca tb θa)
            (resolve (Tyx.tvar wca) wsa) = tb := by
          rw [rename_apply_resolve_of_model _ wsa hmod_u_wsa (Tyx.tvar wca)]
          simp [rename_apply, subst_lookup]
        rw [hc1, hc2]
      have hsem : rename_apply (Subst.scons wca tb θa) (resolve wtf wsa) =
          rename_apply (Subst.scons wca tb θa)
            (resolve (Tyx.tfun [wta] (Tyx.tvar wca)) wsa) :=
        hL.trans hR.symm
      have hraw_sem : rename_apply (Subst.scons wca tb θa) wtf =
          rename_apply (Subst.scons wca tb θa)
            (Tyx.tfun [wta] (Tyx.tvar wca)) :=
        raw_eq_of_model_resolve _ _ hmod_u_wsa _ _ hsem
      obtain ⟨fu, fs, huf⟩ :=
        unify_succeeds_exists_fuel wtf (Tyx.tfun [wta] (Tyx.tvar wca)) wsa
          (Subst.scons wca tb θa) hmod_u_wsa hraw_sem
      have hmod_fs : models_subst (Subst.scons wca tb θa) fs := by
        have hcomp := (unify_preserves_sem_compatible fu).1 wtf _ wsa fs huf
          (Subst.scons wca tb θa) hmod_u_wsa hsem
        exact hcomp
      let F := fuel_of_nat (max (fuel_to_nat f1)
        (max (fuel_to_nat f2) (fuel_to_nat fu)))
      have hle1 : fuel_to_nat f1 ≤ fuel_to_nat F := by
        simp only [F, fuel_to_nat_of_nat]
        exact Nat.le_max_left _ _
      have hle2 : fuel_to_nat f2 ≤ fuel_to_nat F := by
        simp only [F, fuel_to_nat_of_nat]
        exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hleu : fuel_to_nat fu ≤ fuel_to_nat F := by
        simp only [F, fuel_to_nat_of_nat]
        exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hrecfF : w_infer e f s c F =
          some (Wresult.mk_wresult wtf wsf wcf) :=
        w_infer_fuel_mono_type e f s c f1 F hle1 _ hwf
      have hrecaF : w_infer e a wsf wcf F =
          some (Wresult.mk_wresult wta wsa wca) :=
        w_infer_fuel_mono_type e a wsf wcf f2 F hle2 _ hwa
      have hufF : unify wtf (Tyx.tfun [wta] (Tyx.tvar wca)) wsa F =
          some fs :=
        unify_fuel_mono_type fu F wtf _ wsa fs hleu huf
      refine ⟨F, Tyx.tvar wca, fs, wca + 1, Subst.scons wca tb θa, ?_, ?_,
        hmod_fs, ?_⟩
      · simp only [w_infer, hrecfF, hrecaF, hufF]
      · rw [rename_apply_resolve_of_model _ fs hmod_fs (Tyx.tvar wca)]
        simp [rename_apply, subst_lookup]
      · intro v hv
        have h1 : rename_apply (Subst.scons wca tb θa) (Tyx.tvar v) =
            rename_apply θa (Tyx.tvar v) := by
          simp only [rename_apply]
          rw [subst_lookup_cons_ne wca v tb θa (by omega)]
        have h2 := hagreea v (by omega)
        have h3 := hagreef v hv
        exact h1.trans (h2.trans h3)
  | ty_let e' x v body tv tb svars hv hb hkeys ihv ihb =>
      obtain ⟨f1, wtv, wsv, wcv, θv, hwv, htyv, hmodv, hagreev⟩ :=
        ihv hp htri hs he hcov hmodel
      have hbnd := w_infer_below e v s c f1 wtv wsv wcv he hs hwv
      obtain ⟨hcwcv, hwtvb, hwsvb⟩ := hbnd
      have htri_wsv : triangular wsv :=
        w_infer_triangular e v s c f1 wtv wsv wcv htri hwv
      have hcov_v : EnvCover θv e e' :=
        env_cover_agree_below hcov he (fun v hv2 => (hagreev v hv2).symm)
      obtain ⟨hpv, _, _⟩ := hp.infer htri hs he hwv
      have hsch_let : scheme_cover θv
          (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv))
            (free_vars (resolve wtv wsv))))
          (resolve wtv wsv) svars tv := by
        apply let_generated_cover θv e e' wsv wtv tv svars P
          hcov_v hmodv hpv.quantified hpv.unbound htyv
        intro k hk
        exact (hkeys k hk).2
      have hcov_body : EnvCover θv
          (Env.econs x
            (generalize (env_free_vars (env_resolve e wsv)) (resolve wtv wsv)) e)
          (Env.econs x (Scheme.mk_scheme svars tv) e') :=
        EnvCover.econs hsch_let hcov_v
      have he_body : env_below wcv
          (Env.econs x
            (generalize (env_free_vars (env_resolve e wsv)) (resolve wtv wsv)) e) := by
        have hbgen : below wcv (resolve wtv wsv) :=
          below_resolve wcv wtv wsv hwtvb hwsvb
        exact ⟨hbgen, env_below_mono c wcv e he hcwcv⟩
      have hpb : ProtectedEnv (append_int
          (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv))
            (free_vars (resolve wtv wsv)))) P)
          (Env.econs x (Scheme.mk_scheme
            (dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv))
              (free_vars (resolve wtv wsv))))
            (resolve wtv wsv)) e) wsv wcv := by
        have hgen : generalization_keys e wtv wsv =
            dedupe_int (filter_not_in (env_free_vars (env_resolve e wsv))
              (free_vars (resolve wtv wsv))) := rfl
        have := hpv.extend_scheme hwsvb htri_wsv x wtv hwtvb
        rwa [hgen] at this
      obtain ⟨f2, t2, s2, c2, θ2, hwb2, htb2, hmod2, hagree2⟩ :=
        ihb hpb htri_wsv hwsvb he_body hcov_body hmodv
      let F := fuel_of_nat (max (fuel_to_nat f1) (fuel_to_nat f2))
      have hle1 : fuel_to_nat f1 ≤ fuel_to_nat F := by
        simp only [F, fuel_to_nat_of_nat]
        exact Nat.le_max_left _ _
      have hle2 : fuel_to_nat f2 ≤ fuel_to_nat F := by
        simp only [F, fuel_to_nat_of_nat]
        exact Nat.le_max_right _ _
      have hwvF : w_infer e v s c F =
          some (Wresult.mk_wresult wtv wsv wcv) :=
        w_infer_fuel_mono_type e v s c f1 F hle1 _ hwv
      have hwbF : w_infer
          (Env.econs x
            (generalize (env_free_vars (env_resolve e wsv)) (resolve wtv wsv)) e)
          body wsv wcv F =
          some (Wresult.mk_wresult t2 s2 c2) :=
        w_infer_fuel_mono_type _ body wsv wcv f2 F hle2 _ hwb2
      refine ⟨F, t2, s2, c2, θ2, ?_, htb2, hmod2, ?_⟩
      · simp only [w_infer, hwvF, hwbF]
      · intro v hv
        have h1 := hagree2 v (by omega)
        have h2 := hagreev v hv
        exact h1.trans h2

/-! ### principal typing for closed expressions -/

/-- Successful `w_infer` runs are independent of the fuel bound: after
monotone extension to a common fuel, the deterministic result is unique. -/
theorem w_infer_result_unique {e : Env} {ex : Expr} {s : Subst} {c : Int}
    {f g : Fuel} {t1 t2 : Tyx} {s1 s2 : Subst} {c1 c2 : Int}
    (h1 : w_infer e ex s c f = some (Wresult.mk_wresult t1 s1 c1))
    (h2 : w_infer e ex s c g = some (Wresult.mk_wresult t2 s2 c2)) :
    t1 = t2 ∧ s1 = s2 ∧ c1 = c2 := by
  let F := fuel_of_nat (max (fuel_to_nat f) (fuel_to_nat g))
  have hle1 : fuel_to_nat f ≤ fuel_to_nat F := by
    simp only [F, fuel_to_nat_of_nat]
    exact Nat.le_max_left _ _
  have hle2 : fuel_to_nat g ≤ fuel_to_nat F := by
    simp only [F, fuel_to_nat_of_nat]
    exact Nat.le_max_right _ _
  have h1F := w_infer_fuel_mono_type e ex s c f F hle1 _ h1
  have h2F := w_infer_fuel_mono_type e ex s c g F hle2 _ h2
  have hEq : Wresult.mk_wresult t1 s1 c1 = Wresult.mk_wresult t2 s2 c2 := by
    have hsome : some (Wresult.mk_wresult t1 s1 c1) =
        some (Wresult.mk_wresult t2 s2 c2) := h1F.symm.trans h2F
    injection hsome
  injection hEq with ht hs hc
  exact ⟨ht, hs, hc⟩

/-- The empty protected set is trivially protected at the empty environment
and empty substitution. -/
theorem protected_env_empty : ProtectedEnv [] Env.enil Subst.snil 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    simp [mem_int] at hu
  · intro u hu
    simp [mem_int] at hu
  · trivial
  · intro v hv u hu
    simp [mem_int] at hu

/-- Principal typing, arbitrary successful run: for a closed expression, every
`HasTypeHM` typing is an instance of the type produced by any successful
Algorithm W run.  The instance scheme quantifies exactly the free variables of
the resolved inferred type. -/
theorem w_principal_of_success {ex : Expr} {tc t : Tyx} {s' : Subst} {c' : Int}
    {f : Fuel}
    (hty : HasTypeHM Env.enil ex tc)
    (hW : w_infer Env.enil ex Subst.snil 0 f =
      some (Wresult.mk_wresult t s' c')) :
    InstOf (free_vars (resolve t s')) (resolve t s') tc := by
  obtain ⟨g, tg, sg, cg, θg, hgW, hsem, _, _⟩ :=
    w_infer_complete_hm protected_env_empty (by trivial) (subst_below_nil 0)
      (by trivial) EnvCover.enil (models_subst_sn Subst.snil) hty
  obtain ⟨htt, hss, hcc⟩ := w_infer_result_unique hW hgW
  rw [← htt, ← hss] at hsem
  exact instof_free_vars_of_semantic_instance θg _ _ hsem

/-- A successful closed Algorithm W run is itself a Hindley–Milner typing of
the expression at the resolved result type. -/
theorem w_sound_closed {ex : Expr} {t : Tyx} {s' : Subst} {c' : Int}
    {f : Fuel}
    (hW : w_infer Env.enil ex Subst.snil 0 f =
      some (Wresult.mk_wresult t s' c')) :
    HasTypeHM Env.enil ex (resolve t s') := by
  exact w_sound_hm [] Env.enil ex Subst.snil 0 f t s' c'
    (by trivial) (subst_below_nil 0) (by trivial)
    (fun k hk => by simp [mem_int] at hk)
    (fun k hk => by simp [mem_int] at hk)
    (by trivial)
    (fun v hv k hk => by simp [env_free_vars, mem_int] at hv)
    hW

/-- Bundled closed principal-typing statement for one successful run: the
resolved result type is a valid `HasTypeHM` typing, and every `HasTypeHM`
typing of the same closed expression is an instance of it, quantified by the
free variables of the resolved result. -/
theorem w_principal_closed {ex : Expr} {t : Tyx} {s' : Subst} {c' : Int}
    {f : Fuel}
    (hW : w_infer Env.enil ex Subst.snil 0 f =
      some (Wresult.mk_wresult t s' c')) :
    HasTypeHM Env.enil ex (resolve t s') ∧
    ∀ tc : Tyx, HasTypeHM Env.enil ex tc →
      InstOf (free_vars (resolve t s')) (resolve t s') tc := by
  refine ⟨w_sound_closed hW, ?_⟩
  intro tc hty
  exact w_principal_of_success hty hW

/-- Closed principal typing with sufficient fuel: every closed `HasTypeHM`
typing is realized by a successful `w_infer` run whose resolved type is a
valid `HasTypeHM` typing and is more general than every `HasTypeHM` typing of
the expression. -/
theorem w_principal {ex : Expr} {tc : Tyx}
    (hty : HasTypeHM Env.enil ex tc) :
    ∃ f t s' c',
      w_infer Env.enil ex Subst.snil 0 f =
        some (Wresult.mk_wresult t s' c') ∧
      HasTypeHM Env.enil ex (resolve t s') ∧
      ∀ tc' : Tyx, HasTypeHM Env.enil ex tc' →
        InstOf (free_vars (resolve t s')) (resolve t s') tc' := by
  obtain ⟨f, t, s', c', _θ', hW, _hsem, _hmod, _hagree⟩ :=
    w_infer_complete_hm protected_env_empty (by trivial) (subst_below_nil 0)
      (by trivial) EnvCover.enil (models_subst_sn Subst.snil) hty
  have hb := w_principal_closed hW
  exact ⟨f, t, s', c', hW, hb.1, hb.2⟩

end Unify
