/- LetCover.lean — the let-generalization coverage bridge for W completeness.

   When Algorithm W generalizes the type of a let-bound expression, the raw
   scheme produced by `generalize` must cover the candidate scheme stored in
   the declarative environment.  This file proves that coverage directly from
   entrywise environment coverage (`EnvCover`), the candidate model of the
   chronological substitution (`models_subst`), and quantifier protection
   (`env_quant_in_P`). -/

namespace Unify

/-! ### occurrence propagation through `rename_apply`

    `rename_apply` is a single-pass, structure-homomorphic substitution: a
    variable occurring in `t` contributes its whole interpreted image to
    `rename_apply θ t`.  Hence any key occurring in the image of an occurring
    variable occurs in the image of the type. -/

/-- If `z` occurs in `t`, every key of `rename_apply θ (tvar z)` occurs in
    `rename_apply θ t`. -/
theorem occurs_in_rename_apply_image (θ : Subst) (z q : Int) (t : Tyx)
    (hz : occurs_in z t = true)
    (hq : occurs_in q (rename_apply θ (Tyx.tvar z)) = true) :
    occurs_in q (rename_apply θ t) = true := by
  refine free_vars.induct
    (motive_1 := fun ts => occurs_in_list z ts = true →
      occurs_in q (rename_apply θ (Tyx.tvar z)) = true →
      occurs_in_list q (rename_apply_list θ ts) = true)
    (motive_2 := fun t => occurs_in z t = true →
      occurs_in q (rename_apply θ (Tyx.tvar z)) = true →
      occurs_in q (rename_apply θ t) = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hz hq
  · intro x hz hq2
    have hzx : z = x := of_decide_eq_true hz
    subst hzx
    exact hq2
  · intro e ih hz hq2
    simp only [rename_apply, occurs_in]
    exact ih hz hq2
  · intro es ih hz hq2
    simp only [rename_apply, occurs_in]
    exact ih hz hq2
  · intro args ret iha ihr hz hq2
    simp only [rename_apply, occurs_in, occurs_in_list,
      Bool.or_eq_true_iff] at hz ⊢
    cases hz with
    | inl hh => exact Or.inl (iha hh hq2)
    | inr hh => exact Or.inr (ihr hh hq2)
  · intro n xs ih hz hq2
    simp only [rename_apply, occurs_in]
    exact ih hz hq2
  · intro t hvar hlist htuple hfun hcon hz hq2
    cases t with
    | tint => simp only [occurs_in] at hz; nomatch hz
    | tbool => simp only [occurs_in] at hz; nomatch hz
    | tstr => simp only [occurs_in] at hz; nomatch hz
    | tunit => simp only [occurs_in] at hz; nomatch hz
    | tvar x => exact absurd rfl (hvar x)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)
  · intro hz _
    simp only [occurs_in_list] at hz
    nomatch hz
  · intro h2 t2 ihd iht hz hq2
    simp only [rename_apply_list, occurs_in_list, Bool.or_eq_true_iff] at hz ⊢
    cases hz with
    | inl hh => exact Or.inl (ihd hh hq2)
    | inr hh => exact Or.inr (iht hh hq2)

/-! ### the non-capturing concrete instance

    Mapping every quantified key of a candidate scheme to `tint` yields a
    concrete instance.  Any key absent from the scheme's free variables is
    absent from this instance: quantified keys are replaced by `tint`, and
    unquantified keys would have to occur in the body. -/

/-- substitution binding each listed key to `tint` -/
def tint_keys : List Int → Subst
  | [] => Subst.snil
  | k :: ks => Subst.scons k Tyx.tint (tint_keys ks)

theorem subst_refs_tint_keys (v : Int) : ∀ keys : List Int,
    subst_refs v (tint_keys keys) = false := by
  intro keys
  induction keys with
  | nil => rfl
  | cons h2 t2 ih =>
      simp only [tint_keys, subst_refs, ih, occurs_in, Bool.false_or]

theorem mem_int_tint_keys_bound {k : Int} {keys : List Int}
    (h : mem_int k keys = true) : bound_in k (tint_keys keys) = true := by
  induction keys with
  | nil => simp [tint_keys, mem_int] at h
  | cons h2 t2 ih =>
      simp only [mem_int, Bool.or_eq_true_iff] at h
      simp only [tint_keys, bound_in, Bool.or_eq_true_iff]
      cases h with
      | inl hd =>
          have hh2k : h2 = k := of_decide_eq_true hd
          exact Or.inl (decide_eq_true hh2k.symm)
      | inr ht => exact Or.inr (ih ht)

theorem bound_in_tint_keys {k : Int} {keys : List Int}
    (h : bound_in k (tint_keys keys) = true) : mem_int k keys = true := by
  induction keys with
  | nil => simp [tint_keys, bound_in] at h
  | cons h2 t2 ih =>
      simp only [tint_keys, bound_in, Bool.or_eq_true_iff] at h
      simp only [mem_int, Bool.or_eq_true_iff]
      cases h with
      | inl hd =>
          have hkh : k = h2 := of_decide_eq_true hd
          exact Or.inl (decide_eq_true hkh.symm)
      | inr ht => exact Or.inr (ih ht)

/-- A key that is not scheme-free of `⟨csvars, cbody⟩` does not occur in the
    all-`tint` instance of that scheme. -/
theorem occurs_rename_tint_keys_imp_scheme_free (csvars : List Int) (cbody : Tyx)
    (q : Int)
    (hq : mem_int q (scheme_free_vars (Scheme.mk_scheme csvars cbody)) = false) :
    occurs_in q (rename_apply (tint_keys csvars) cbody) = false := by
  cases hocc : occurs_in q (rename_apply (tint_keys csvars) cbody) with
  | false => rfl
  | true =>
      exfalso
      have hsr := rename_vars_from_sharp cbody (tint_keys csvars) q hocc
      have hts := subst_refs_tint_keys q csvars
      cases hsr with
      | inl hpair =>
          obtain ⟨hbody, hbnd⟩ := hpair
          have hqcs : mem_int q csvars = false := by
            cases hmem : mem_int q csvars with
            | true =>
                have hb := mem_int_tint_keys_bound hmem
                rw [hb] at hbnd
                nomatch hbnd
            | false => rfl
          have hqfv : mem_int q (free_vars cbody) = true :=
            mem_free_vars_of_occurs cbody q hbody
          have hsf := (mem_scheme_free_vars q csvars cbody).mpr ⟨hqfv, hqcs⟩
          rw [hsf] at hq
          nomatch hq
      | inr hrs =>
          rw [hts] at hrs
          nomatch hrs

/-! ### the raw-scheme witness substitution

    Given a candidate instance assignment `rs` (which binds only candidate
    quantified keys) and the candidate assignment `θ`, the raw witness `ψ`
    binds each variable occurring in the resolved bound type `B` to the
    composite image `rs(θ(v))`.  On non-quantified variables this composite
    collapses back to `θ(v)`, which is exactly the agreement `scheme_cover`
    demands. -/

/-- substitution sending each listed key `v` to `rs(θ(v))` -/
def let_cover_subst (rs θ : Subst) : List Int → Subst
  | [] => Subst.snil
  | v :: vs =>
      Subst.scons v (rename_apply rs (rename_apply θ (Tyx.tvar v)))
        (let_cover_subst rs θ vs)

theorem subst_lookup_let_cover_subst (rs θ : Subst) (v : Int) (vs : List Int)
    (h : mem_int v vs = true) :
    subst_lookup v (let_cover_subst rs θ vs) =
      some (rename_apply rs (rename_apply θ (Tyx.tvar v))) := by
  induction vs with
  | nil =>
      simp only [mem_int] at h
      nomatch h
  | cons h2 t2 ih =>
      simp only [let_cover_subst, subst_lookup]
      simp only [mem_int, Bool.or_eq_true_iff] at h
      split
      · rename_i hd
        have hh2v : h2 = v := of_decide_eq_true hd
        rw [hh2v]
      · rename_i hd
        have hmem : mem_int v t2 = true := by
          cases h with
          | inl hd2 =>
              have hh2v : h2 = v := of_decide_eq_true hd2
              subst hh2v
              simp at hd
          | inr ht => exact ht
        exact ih hmem

/-- leaf computation of the witness substitution -/
theorem rename_apply_let_cover_tvar (rs θ : Subst) (B : Tyx) (v : Int)
    (hv : occurs_in v B = true) :
    rename_apply (let_cover_subst rs θ (free_vars B)) (Tyx.tvar v) =
      rename_apply rs (rename_apply θ (Tyx.tvar v)) := by
  have hmem : mem_int v (free_vars B) = true := mem_free_vars_of_occurs B v hv
  have hlook := subst_lookup_let_cover_subst rs θ v (free_vars B) hmem
  simp only [rename_apply, hlook]

/-- a substitution that binds no occurring variable acts as the identity -/
theorem rename_apply_eq_self_of_forall_unbound (s : Subst) (t : Tyx)
    (h : ∀ v, occurs_in v t = true → bound_in v s = false) :
    rename_apply s t = t :=
  rename_apply_no_keys t s (fun v hv => not_bound_lookup_none s v (h v hv))

/-- composition congruence: if `ψ` agrees with `rs ∘ θ` on the leaf of every
    variable occurring in `t`, then `rename_apply ψ t` is the composite
    action.  This is the `rename_apply_extend_renaming_comp` pattern with
    the composite substitution supplied pointwise. -/
theorem rename_apply_comp_agree (rs θ ψ : Subst) (t : Tyx)
    (hpoint : ∀ v, occurs_in v t = true →
      rename_apply rs (rename_apply θ (Tyx.tvar v)) =
        rename_apply ψ (Tyx.tvar v)) :
    rename_apply rs (rename_apply θ t) = rename_apply ψ t := by
  refine free_vars.induct
    (motive_1 := fun ts =>
      (∀ v, occurs_in_list v ts = true →
        rename_apply rs (rename_apply θ (Tyx.tvar v)) =
          rename_apply ψ (Tyx.tvar v)) →
      rename_apply_list rs (rename_apply_list θ ts) =
        rename_apply_list ψ ts)
    (motive_2 := fun t2 =>
      (∀ v, occurs_in v t2 = true →
        rename_apply rs (rename_apply θ (Tyx.tvar v)) =
          rename_apply ψ (Tyx.tvar v)) →
      rename_apply rs (rename_apply θ t2) = rename_apply ψ t2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hpoint
  · intro v hh
    exact hh v (decide_eq_true rfl)
  · intro e ih h
    simp only [rename_apply, ih h]
  · intro es ih h
    simp only [rename_apply, ih h]
  · intro args ret iha ihr h
    simp only [rename_apply]
    rw [iha (fun v hv => h v (by
          simp only [occurs_in, Bool.or_eq_true_iff]; exact Or.inl hv)),
        ihr (fun v hv => h v (by
          simp only [occurs_in, Bool.or_eq_true_iff]; exact Or.inr hv))]
  · intro n xs ih h
    simp only [rename_apply, ih h]
  · intro t2 hvar hlist htuple hfun hcon _
    cases t2 with
    | tint => rfl
    | tbool => rfl
    | tstr => rfl
    | tunit => rfl
    | tvar v => exact absurd rfl (hvar v)
    | tlist e => exact absurd rfl (hlist e)
    | ttuple es => exact absurd rfl (htuple es)
    | tfun args ret => exact absurd rfl (hfun args ret)
    | tcon n xs => exact absurd rfl (hcon n xs)
  · intro _
    rfl
  · intro hd tl ihd iht h
    simp only [rename_apply_list]
    rw [ihd (fun v hv => h v (by
          simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inl hv)),
        iht (fun v hv => h v (by
          simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inr hv))]

/-! ### coverage lemmas

    Step 1: on a paired scheme, every type key occurring in the candidate
    assignment of a raw scheme-free variable is free in the paired concrete
    scheme — hence free in the concrete environment.  The all-`tint`
    instance of the concrete scheme is a legal `InstOf` witness; coverage
    transports the key occurrence back to that instance, where quantified
    keys have been erased to `tint`. -/

theorem scheme_cover_key_free {θ : Subst} {svars : List Int} {body : Tyx}
    {csvars : List Int} {cbody : Tyx} {v q : Int}
    (hcov : scheme_cover θ svars body csvars cbody)
    (hvbody : occurs_in v body = true) (hvnot : mem_int v svars = false)
    (hq : occurs_in q (rename_apply θ (Tyx.tvar v)) = true) :
    mem_int q (scheme_free_vars (Scheme.mk_scheme csvars cbody)) = true := by
  have hinst : InstOf csvars cbody (rename_apply (tint_keys csvars) cbody) :=
    ⟨tint_keys csvars, fun k hk => bound_in_tint_keys hk, rfl⟩
  obtain ⟨ψ, hfree, hbody⟩ := hcov _ hinst
  have hψv : occurs_in q (rename_apply ψ (Tyx.tvar v)) = true := by
    rw [hfree v hvbody hvnot]
    exact hq
  have himg := occurs_in_rename_apply_image ψ v q body hvbody hψv
  rw [hbody] at himg
  have hsf : mem_int q (scheme_free_vars (Scheme.mk_scheme csvars cbody)) =
      true := by
    cases hmem : mem_int q (scheme_free_vars (Scheme.mk_scheme csvars cbody))
      with
    | false =>
        have hfalse :=
          occurs_rename_tint_keys_imp_scheme_free csvars cbody q hmem
        rw [hfalse] at himg
        nomatch himg
    | true => rfl
  exact hsf

/-- Step 1 lifted to environments: a key occurring in the candidate image of
    a raw environment-free variable is free in the concrete environment. -/
theorem env_cover_free_key {θ : Subst} {e ce : Env} {v q : Int}
    (hcov : EnvCover θ e ce)
    (hv : mem_int v (env_free_vars e) = true)
    (hq : occurs_in q (rename_apply θ (Tyx.tvar v)) = true) :
    mem_int q (env_free_vars ce) = true := by
  revert hv hq
  induction hcov with
  | enil =>
      intro hv hq
      simp only [env_free_vars, mem_int] at hv
      nomatch hv
  | econs hsch htail ih =>
      rename_i x svars body csvars cbody etail cetail
      intro hv hq
      simp only [env_free_vars, mem_append_int, Bool.or_eq_true_iff] at hv
      cases hv with
      | inl hhead =>
          obtain ⟨hvfv, hvnot⟩ :=
            (mem_scheme_free_vars v svars body).mp hhead
          have hqsf := scheme_cover_key_free hsch
            (occurs_of_mem_free_vars body v hvfv) hvnot hq
          simp only [env_free_vars, mem_append_int, Bool.or_eq_true_iff]
          exact Or.inl hqsf
      | inr htailmem =>
          have hq' := ih htailmem hq
          simp only [env_free_vars, mem_append_int, Bool.or_eq_true_iff]
          exact Or.inr hq'

/-- Step 2: a variable free in the resolved environment exposes, through a
    raw environment-free source and the model of `s`, every key of its
    candidate image as free in the concrete environment. -/
theorem env_resolve_free_key_ce {θ : Subst} {e ce : Env} {s : Subst}
    {P : List Int} {v q : Int}
    (hcov : EnvCover θ e ce)
    (hquant : env_quant_in_P P e)
    (hunbound : ∀ k, mem_int k P = true → bound_in k s = false)
    (hmodel : models_subst θ s)
    (hv : mem_int v (env_free_vars (env_resolve e s)) = true)
    (hq : occurs_in q (rename_apply θ (Tyx.tvar v)) = true) :
    mem_int q (env_free_vars ce) = true := by
  obtain ⟨u, hu, hocc⟩ :=
    env_resolve_source_free P e s v hquant hunbound hv
  have himg := occurs_in_rename_apply_image θ v q
    (resolve (Tyx.tvar u) s) hocc hq
  rw [rename_apply_resolve_of_model θ s hmodel (Tyx.tvar u)] at himg
  exact env_cover_free_key hcov hu himg

/-- THE LET BRIDGE.  The scheme produced by `generalize` on the resolved
    bound type covers the candidate let scheme: every candidate instance is
    realized by the composite witness `rs ∘ θ` restricted to the occurring
    variables, which agrees with `θ` exactly on the non-quantified
    (environment-resolved-free) variables because their candidate images
    contain no candidate quantified keys. -/
theorem let_generated_cover (θ : Subst) (e ce : Env) (s : Subst)
    (wtv : Tyx) (tv : Tyx) (csvars : List Int) (P : List Int)
    (hcov : EnvCover θ e ce)
    (hmodel : models_subst θ s)
    (hquant : env_quant_in_P P e)
    (hunbound : ∀ k, mem_int k P = true → bound_in k s = false)
    (htv : rename_apply θ (resolve wtv s) = tv)
    (hQ : ∀ q, mem_int q csvars = true →
      mem_int q (env_free_vars ce) = false) :
    scheme_cover θ
      (dedupe_int (filter_not_in (env_free_vars (env_resolve e s))
        (free_vars (resolve wtv s))))
      (resolve wtv s) csvars tv := by
  intro t htinst
  obtain ⟨rs, hrsbound, hrst⟩ := htinst
  have hcomp : rename_apply rs (rename_apply θ (resolve wtv s)) = t := by
    rw [htv, hrst]
  refine ⟨let_cover_subst rs θ (free_vars (resolve wtv s)), ?_, ?_⟩
  · intro v hvocc hvnot
    have hvfree : mem_int v (env_free_vars (env_resolve e s)) = true := by
      cases h1 : mem_int v (env_free_vars (env_resolve e s)) with
      | false =>
          have h2 := (mem_generalize_svars _ _ _).mpr ⟨hvocc, h1⟩
          have h2' : mem_int v
              (dedupe_int (filter_not_in (env_free_vars (env_resolve e s))
                (free_vars (resolve wtv s)))) = true := h2
          rw [h2'] at hvnot
          nomatch hvnot
      | true => rfl
    have hleaf := rename_apply_let_cover_tvar rs θ (resolve wtv s) v hvocc
    rw [hleaf]
    apply rename_apply_eq_self_of_forall_unbound
    intro u huocc
    cases hub : bound_in u rs with
    | false => rfl
    | true =>
        exfalso
        have hmemq : mem_int u csvars = true := hrsbound u hub
        have hce : mem_int u (env_free_vars ce) = false := hQ u hmemq
        have hce2 : mem_int u (env_free_vars ce) = true :=
          env_resolve_free_key_ce hcov hquant hunbound hmodel hvfree huocc
        rw [hce2] at hce
        nomatch hce
  · have hceq := rename_apply_comp_agree rs θ _ (resolve wtv s)
      (fun v hv => (rename_apply_let_cover_tvar rs θ (resolve wtv s) v hv).symm)
    rw [← hceq]
    exact hcomp

end Unify
