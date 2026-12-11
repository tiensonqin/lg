/- WCompleteness.lean — Algorithm W completeness and principal typing.

   This companion develops the declarative-to-algorithm direction.  The
   environment correspondence is semantic: a raw scheme covers a candidate
   scheme when every candidate instance is realized by a substitution which
   agrees with the candidate assignment on the raw scheme's free variables.
   Keeping this as an instance-set relation avoids capture by the named
   quantifiers stored in `Scheme`. -/

namespace Unify

/-- Agreement of interpreted type variables gives agreement on the type.
    This is the finite-substitution action lemma used when the candidate
    assignment is refined only at fresh keys. -/
theorem rename_apply_agrees_on (a b : Subst) (t : Tyx)
    (hvar : ∀ v, occurs_in v t = true →
      rename_apply a (Tyx.tvar v) = rename_apply b (Tyx.tvar v)) :
    rename_apply a t = rename_apply b t := by
  refine free_vars.induct
    (motive_1 := fun ts =>
      (∀ v, occurs_in_list v ts = true →
        rename_apply a (Tyx.tvar v) = rename_apply b (Tyx.tvar v)) →
        rename_apply_list a ts = rename_apply_list b ts)
    (motive_2 := fun t =>
      (∀ v, occurs_in v t = true →
        rename_apply a (Tyx.tvar v) = rename_apply b (Tyx.tvar v)) →
        rename_apply a t = rename_apply b t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t hvar
  · intro v hh
    exact hh v (decide_eq_true rfl)
  · intro t ih h
    simp only [rename_apply, ih h]
  · intro ts ih h
    simp only [rename_apply, ih h]
  · intro args ret iha ihr h
    simp only [rename_apply]
    rw [iha (fun v hv => h v (by
          simp only [occurs_in, Bool.or_eq_true_iff]; exact Or.inl hv)),
        ihr (fun v hv => h v (by
          simp only [occurs_in, Bool.or_eq_true_iff]; exact Or.inr hv))]
  · intro name args ih h
    simp only [rename_apply, ih h]
  · intro t hvar hlist htuple hfun hcon _
    cases t with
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
  · intro t ts iht ihts h
    simp only [rename_apply_list]
    rw [iht (fun v hv => h v (by
          simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inl hv)),
        ihts (fun v hv => h v (by
          simp only [occurs_in_list, Bool.or_eq_true_iff]; exact Or.inr hv))]

/-- A raw scheme covers a candidate scheme relative to candidate assignment
    `θ` when every candidate instance is the image of a raw instance whose
    non-quantified variables are interpreted by `θ`.  The witness `ψ` may
    assign the quantified variables arbitrarily; its agreement condition is
    exactly the semantic instance inclusion needed by the induction. -/
def scheme_cover (θ : Subst) (svars : List Int) (body : Tyx)
    (csvars : List Int) (cbody : Tyx) : Prop :=
  ∀ t, InstOf csvars cbody t →
    ∃ ψ : Subst,
      (∀ v, occurs_in v body = true → mem_int v svars = false →
        rename_apply ψ (Tyx.tvar v) = rename_apply θ (Tyx.tvar v)) ∧
      rename_apply ψ body = t

/-- Entrywise environment correspondence.  The variable keys are required
    to agree positionally, so shadowing is handled by the same first-match
    discipline as `env_lookup`. -/
inductive EnvCover (θ : Subst) : Env → Env → Prop where
  | enil : EnvCover θ Env.enil Env.enil
  | econs {x : Int} {svars : List Int} {body : Tyx}
      {csvars : List Int} {cbody : Tyx} {e ce : Env}
      (hsch : scheme_cover θ svars body csvars cbody)
      (htail : EnvCover θ e ce) :
      EnvCover θ (Env.econs x (Scheme.mk_scheme svars body) e)
        (Env.econs x (Scheme.mk_scheme csvars cbody) ce)

/-- Coverage is preserved when two candidate assignments agree on every
    free variable of the raw scheme body. -/
theorem scheme_cover_agree {θ θ' : Subst} {svars : List Int} {body : Tyx}
    {csvars : List Int} {cbody : Tyx}
    (hcov : scheme_cover θ svars body csvars cbody)
    (hagree : ∀ v, occurs_in v body = true → mem_int v svars = false →
      rename_apply θ (Tyx.tvar v) = rename_apply θ' (Tyx.tvar v)) :
    scheme_cover θ' svars body csvars cbody := by
  intro t ht
  obtain ⟨ψ, hfree, hbody⟩ := hcov t ht
  refine ⟨ψ, ?_, hbody⟩
  intro v hv hnv
  rw [hfree v hv hnv]
  exact hagree v hv hnv

/-- A successful lookup in the candidate environment has a matching raw
    entry covered by the corresponding raw scheme. -/
theorem env_cover_lookup {θ : Subst} {x : Int} {e ce : Env}
    {csvars : List Int} {cbody : Tyx}
    (hcov : EnvCover θ e ce)
    (hlook : env_lookup x ce = some (Scheme.mk_scheme csvars cbody)) :
    ∃ svars body, env_lookup x e = some (Scheme.mk_scheme svars body) ∧
      scheme_cover θ svars body csvars cbody := by
  induction hcov generalizing x csvars cbody with
  | enil =>
      simp only [env_lookup] at hlook
      nomatch hlook
  | econs hsch htail ih =>
      rename_i x0 svars0 body0 csvars0 cbody0 e0 ce0
      by_cases hx : x0 = x
      · subst hx
        simp only [env_lookup, decide_eq_true rfl] at hlook
        injection hlook with hschEq
        injection hschEq with hcv hb
        subst hcv
        subst hb
        refine ⟨svars0, body0, ?_, hsch⟩
        simp [env_lookup]
      · have hdec : decide (x0 = x) = false := decide_eq_false hx
        simp only [env_lookup, hdec] at hlook ⊢
        exact ih hlook

/-- Every free variable of a bounded scheme body is below the bound. -/
theorem scheme_free_vars_below (c : Int) (svars : List Int) (body : Tyx)
    (hb : below c body) (v : Int)
    (hmem : mem_int v (scheme_free_vars (Scheme.mk_scheme svars body)) = true) :
    v < c := by
  have hparts := (mem_scheme_free_vars v svars body).mp hmem
  exact hb v (occurs_of_mem_free_vars body v hparts.1)

/-- Agreement below a counter lifts to all free variables of every scheme
    in a bounded environment. -/
theorem env_scheme_agree_below {θ θ' : Subst} {c : Int} {e : Env}
    (he : env_below c e)
    (hagree : ∀ v, v < c →
      rename_apply θ (Tyx.tvar v) = rename_apply θ' (Tyx.tvar v)) :
    ∀ x svars body, env_lookup x e = some (Scheme.mk_scheme svars body) →
      ∀ v, occurs_in v body = true → mem_int v svars = false →
        rename_apply θ (Tyx.tvar v) = rename_apply θ' (Tyx.tvar v) := by
  intro x svars body hlook v hv hnv
  have hb := env_lookup_below c e x svars body he hlook
  exact hagree v (hb v hv)

/-- Stability of entrywise coverage: changing the candidate assignment only
    above the environment watermark preserves the semantic instance
    inclusion for every raw scheme. -/
theorem env_cover_agree_below {θ θ' : Subst} {c : Int} {e ce : Env}
    (hcov : EnvCover θ e ce) (he : env_below c e)
    (hagree : ∀ v, v < c →
      rename_apply θ (Tyx.tvar v) = rename_apply θ' (Tyx.tvar v)) :
    EnvCover θ' e ce := by
  revert hcov he hagree
  induction e generalizing ce with
  | enil =>
      intro hcov he hagree
      cases hcov with
      | enil => exact EnvCover.enil
  | econs x sch etail ih =>
      intro hcov he hagree
      cases sch with
      | mk_scheme svars body =>
          cases hcov with
          | econs hsch htail =>
              rename_i csvars cbody cetail
              simp only [env_below] at he
              have hlook : env_lookup x
                  (Env.econs x (Scheme.mk_scheme svars body) etail) =
                    some (Scheme.mk_scheme svars body) := by
                simp [env_lookup]
              have hs' : scheme_cover θ' svars body csvars cbody := by
                apply scheme_cover_agree hsch
                intro v hv hnv
                exact hagree v (he.1 v hv)
              have htail' := ih htail he.2 hagree
              exact EnvCover.econs hs' htail'

/-- Ordinary scheme generalization: the first scheme's instance set
    contains the second's, and its free variables are a subset.  The free
    variable condition is what lets let-generalization side conditions be
    transported from a more specific environment to a more general one. -/
def scheme_more_general (svars : List Int) (body : Tyx)
    (csvars : List Int) (cbody : Tyx) : Prop :=
  (∀ t, InstOf csvars cbody t → InstOf svars body t) ∧
  (∀ v, mem_int v (scheme_free_vars (Scheme.mk_scheme svars body)) = true →
    mem_int v (scheme_free_vars (Scheme.mk_scheme csvars cbody)) = true)

/-- Pointwise environment generalization with matching keys. -/
inductive EnvMoreGeneral : Env → Env → Prop where
  | enil : EnvMoreGeneral Env.enil Env.enil
  | econs {x : Int} {svars : List Int} {body : Tyx}
      {csvars : List Int} {cbody : Tyx} {e ce : Env}
      (hsch : scheme_more_general svars body csvars cbody)
      (htail : EnvMoreGeneral e ce) :
      EnvMoreGeneral (Env.econs x (Scheme.mk_scheme svars body) e)
        (Env.econs x (Scheme.mk_scheme csvars cbody) ce)

theorem scheme_more_general_refl (svars : List Int) (body : Tyx) :
    scheme_more_general svars body svars body := by
  constructor
  · intro t ht; exact ht
  · intro v hv; exact hv

/-- A successful lookup in the specific environment has a matching general
    entry. -/
theorem env_more_general_lookup {x : Int} {e ce : Env}
    {csvars : List Int} {cbody : Tyx}
    (hcov : EnvMoreGeneral e ce)
    (hlook : env_lookup x ce = some (Scheme.mk_scheme csvars cbody)) :
    ∃ svars body, env_lookup x e = some (Scheme.mk_scheme svars body) ∧
      scheme_more_general svars body csvars cbody := by
  induction hcov generalizing x csvars cbody with
  | enil =>
      simp only [env_lookup] at hlook
      nomatch hlook
  | econs hsch htail ih =>
      rename_i x0 svars0 body0 csvars0 cbody0 e0 ce0
      by_cases hx : x0 = x
      · subst hx
        simp only [env_lookup, decide_eq_true rfl] at hlook
        injection hlook with hschEq
        injection hschEq with hcv hb
        subst hcv
        subst hb
        refine ⟨svars0, body0, ?_, hsch⟩
        simp [env_lookup]
      · have hdec : decide (x0 = x) = false := decide_eq_false hx
        simp only [env_lookup, hdec] at hlook ⊢
        exact ih hlook

/-- Environment free variables are monotone under scheme generalization. -/
theorem mem_env_free_vars_more_general {e ce : Env} (hcov : EnvMoreGeneral e ce)
    (v : Int) :
    mem_int v (env_free_vars e) = true →
      mem_int v (env_free_vars ce) = true := by
  induction hcov with
  | enil => intro hv; exact hv
  | econs hsch htail ih =>
      rename_i x svars body csvars cbody e0 ce0
      intro hv
      simp only [env_free_vars, mem_append_int, Bool.or_eq_true_iff] at hv ⊢
      cases hv with
      | inl hh =>
          exact Or.inl (hsch.2 v hh)
      | inr hh =>
          exact Or.inr (ih hh)

/-- Any well-typed derivation survives replacing every context entry by a
    more general scheme with a subset of free variables.  This is the
    context-weakening half of completeness. -/
theorem has_type_hm_of_env_more_general {e ce : Env} {ex : Expr} {t : Tyx}
    (h : HasTypeHM ce ex t) (hcov : EnvMoreGeneral e ce) :
    HasTypeHM e ex t := by
  revert hcov
  induction h generalizing e with
  | ty_int ce' n =>
      intro hcov
      exact HasTypeHM.ty_int e n
  | ty_var ce' x svars body t' hlook hinst =>
      intro hcov
      obtain ⟨rsvars, rbody, hrawlook, hmg⟩ :=
        env_more_general_lookup hcov hlook
      exact HasTypeHM.ty_var e x rsvars rbody t' hrawlook (hmg.1 t' hinst)
  | ty_lam ce' x body a b hh ih =>
      intro hcov
      have hcov' : EnvMoreGeneral
          (Env.econs x (Scheme.mk_scheme [] a) e)
          (Env.econs x (Scheme.mk_scheme [] a) ce') :=
        EnvMoreGeneral.econs (scheme_more_general_refl [] a) hcov
      exact HasTypeHM.ty_lam e x body a b (ih hcov')
  | ty_app ce' f a ta tb hf ha ihf iha =>
      intro hcov
      exact HasTypeHM.ty_app e f a ta tb (ihf hcov) (iha hcov)
  | ty_let ce' x v body tv tb svars hv hb hkeys ihv ihb =>
      intro hcov
      have hcov' : EnvMoreGeneral
          (Env.econs x (Scheme.mk_scheme svars tv) e)
          (Env.econs x (Scheme.mk_scheme svars tv) ce') :=
        EnvMoreGeneral.econs (scheme_more_general_refl svars tv) hcov
      refine HasTypeHM.ty_let e x v body tv tb svars (ihv hcov) (ihb hcov') ?_
      intro k hk
      have hkce := hkeys k hk
      refine ⟨hkce.1, ?_⟩
      cases hmem : mem_int k (env_free_vars e) with
      | false => rfl
      | true =>
          have hce := mem_env_free_vars_more_general hcov k hmem
          rw [hkce.2] at hce
          exact Bool.noConfusion hce

/-- A finite substitution models a chronological substitution state when
    interpreting a resolved variable is the same as interpreting the
    variable itself.  This is the candidate-solution invariant used by the
    completeness induction. -/
def models_subst (θ s : Subst) : Prop :=
  ∀ x, rename_apply θ (resolve (Tyx.tvar x) s) =
    rename_apply θ (Tyx.tvar x)

theorem models_subst_sn (θ : Subst) : models_subst θ Subst.snil := by
  intro x
  rw [resolve_sn]

/-- Compatibility lifts from variables to every type. -/
theorem rename_apply_resolve_of_model (θ s : Subst)
    (hmodel : models_subst θ s) (t : Tyx) :
    rename_apply θ (resolve t s) = rename_apply θ t := by
  refine rename_apply.induct θ
    (motive_1 := fun ts => rename_apply_list θ (resolve_list ts s) = rename_apply_list θ ts)
    (motive_2 := fun t2 => rename_apply θ (resolve t2 s) = rename_apply θ t2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x ov _
    exact hmodel x
  · intro x _
    exact hmodel x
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

/-- Pointwise list form of model lifting. -/
theorem rename_apply_resolve_list_of_model (θ s : Subst)
    (hmodel : models_subst θ s) (ts : List Tyx) :
    rename_apply_list θ (resolve_list ts s) = rename_apply_list θ ts := by
  induction ts with
  | nil => simp only [resolve_list, rename_apply_list]
  | cons hd tl ih =>
      simp only [resolve_list, rename_apply_list,
        rename_apply_resolve_of_model θ s hmodel hd, ih]

/-- Interpreted equality in a modeled state collapses to raw semantic
    equality. -/
theorem raw_eq_of_model_resolve (θ s : Subst) (hmodel : models_subst θ s)
    (a b : Tyx)
    (hsem : rename_apply θ (resolve a s) = rename_apply θ (resolve b s)) :
    rename_apply θ a = rename_apply θ b := by
  rw [← rename_apply_resolve_of_model θ s hmodel a,
    ← rename_apply_resolve_of_model θ s hmodel b]
  exact hsem

/-- List form of interpreted-to-raw semantic equality. -/
theorem raw_list_eq_of_model_resolve (θ s : Subst) (hmodel : models_subst θ s)
    (xs ys : List Tyx)
    (hsem : rename_apply_list θ (resolve_list xs s) =
      rename_apply_list θ (resolve_list ys s)) :
    rename_apply_list θ xs = rename_apply_list θ ys := by
  rw [← rename_apply_resolve_list_of_model θ s hmodel xs,
    ← rename_apply_resolve_list_of_model θ s hmodel ys]
  exact hsem

/-- Raw semantic equality is preserved by resolution in a modeled state. -/
theorem sem_resolve_eq_of_raw_model (θ s : Subst) (hmodel : models_subst θ s)
    (a b : Tyx)
    (hraw : rename_apply θ a = rename_apply θ b) :
    rename_apply θ (resolve a s) = rename_apply θ (resolve b s) := by
  rw [rename_apply_resolve_of_model θ s hmodel a,
    rename_apply_resolve_of_model θ s hmodel b]
  exact hraw

/-- A variable at or above the counter cannot be referenced by a
    below-counter substitution. -/
theorem subst_refs_false_of_below (c x : Int) (s : Subst)
    (hs : subst_below c s) (hx : c ≤ x) : subst_refs x s = false := by
  cases h : subst_refs x s with
  | false => rfl
  | true =>
      have hlt := subst_refs_below x c s h hs
      omega

/-- Resolution of a different variable cannot expose a fresh key from a
    below-counter substitution. -/
theorem occurs_resolve_tvar_ne_fresh (c x v : Int) (s : Subst)
    (hs : subst_below c s) (hx : c ≤ x) (hvne : v ≠ x) :
    occurs_in x (resolve (Tyx.tvar v) s) = false := by
  cases h : occurs_in x (resolve (Tyx.tvar v) s) with
  | false => rfl
  | true =>
      have hf := vars_from (Tyx.tvar v) s x h
      cases hf with
      | inl hi =>
          simp only [occurs_in] at hi
          have hxv : x = v := of_decide_eq_true hi
          exfalso
          exact hvne hxv.symm
      | inr hr =>
          have hlt := subst_refs_below x c s hr hs
          omega

/-- A fresh head binding is invisible to lookups of other keys. -/
theorem subst_lookup_cons_ne (x u : Int) (ty : Tyx) (θ : Subst) (hxne : x ≠ u) :
    subst_lookup u (Subst.scons x ty θ) = subst_lookup u θ := by
  simp [subst_lookup, hxne]

/-- Assigning a fresh key in front of a modeled substitution preserves the
    model.  Freshness is numeric: keys and binding variables of `s` are
    below `c`, while the new key is at or above `c`. -/
theorem models_subst_cons_fresh (θ s : Subst) (x : Int) (ty : Tyx) (c : Int)
    (hs : subst_below c s) (hx : c ≤ x)
    (hmodel : models_subst θ s) :
    models_subst (Subst.scons x ty θ) s := by
  intro v
  by_cases hvx : v = x
  · subst v
    have hub : bound_in x s = false := subst_below_unbound c s x hs hx
    rw [resolve_unbound_self x s hub]
  · have hres := occurs_resolve_tvar_ne_fresh c x v s hs hx hvx
    have hvar : ∀ u, occurs_in u (resolve (Tyx.tvar v) s) = true →
        rename_apply (Subst.scons x ty θ) (Tyx.tvar u) =
          rename_apply θ (Tyx.tvar u) := by
      intro u hu
      have hux : u ≠ x := by
        intro hux
        subst u
        rw [hres] at hu
        exact Bool.noConfusion hu
      have hxne : x ≠ u := fun h => hux h.symm
      have hlook := subst_lookup_cons_ne x u ty θ hxne
      simp only [rename_apply]
      rw [hlook]
    calc
      rename_apply (Subst.scons x ty θ) (resolve (Tyx.tvar v) s)
          = rename_apply θ (resolve (Tyx.tvar v) s) :=
        rename_apply_agrees_on _ _ _ hvar
      _ = rename_apply θ (Tyx.tvar v) := hmodel v
      _ = rename_apply (Subst.scons x ty θ) (Tyx.tvar v) := by
        have hxne : x ≠ v := fun h => hvx h.symm
        have hlook := subst_lookup_cons_ne x v ty θ hxne
        simp only [rename_apply]
        rw [hlook]

/-- Changing a candidate assignment only above the substitution watermark
    preserves the model.  This is the assignment-side analogue of the
    environment stability lemma. -/
theorem models_subst_agree_below (θ θ' s : Subst) (c : Int)
    (hs : subst_below c s) (hmodel : models_subst θ s)
    (hagree : ∀ v, v < c →
      rename_apply θ (Tyx.tvar v) = rename_apply θ' (Tyx.tvar v)) :
    models_subst θ' s := by
  intro x
  by_cases hxc : x < c
  · have hxbelow : below c (Tyx.tvar x) := by
      intro u hu
      have hux : u = x := of_decide_eq_true hu
      omega
    have hresbelow : below c (resolve (Tyx.tvar x) s) :=
      below_resolve c _ s hxbelow hs
    have hvar : ∀ u, occurs_in u (resolve (Tyx.tvar x) s) = true →
        rename_apply θ (Tyx.tvar u) = rename_apply θ' (Tyx.tvar u) := by
      intro u hu
      exact hagree u (hresbelow u hu)
    calc
      rename_apply θ' (resolve (Tyx.tvar x) s)
          = rename_apply θ (resolve (Tyx.tvar x) s) :=
        (rename_apply_agrees_on θ θ' _ hvar).symm
      _ = rename_apply θ (Tyx.tvar x) := hmodel x
      _ = rename_apply θ' (Tyx.tvar x) := hagree x hxc
  · have hub : bound_in x s = false := subst_below_unbound c s x hs (by omega)
    rw [resolve_unbound_self x s hub]

/-- Every quantified variable is sent by `build_renaming` to a fresh
    variable in the counter interval. -/
theorem build_renaming_lookup_mem (xs : List Int) (c k : Int)
    (rs : Subst) (rn : Int)
    (hbuild : build_renaming xs c = Renaming.mk_renaming rs rn)
    (hk : mem_int k xs = true) :
    ∃ f, subst_lookup k rs = some (Tyx.tvar f) ∧ c ≤ f ∧ f < rn := by
  induction xs generalizing c rs rn with
  | nil =>
      simp only [mem_int] at hk
      nomatch hk
  | cons hd tl ih =>
      cases hrec : build_renaming tl (c + 1) with
      | mk_renaming rs2 rn2 =>
          simp only [build_renaming, hrec] at hbuild
          injection hbuild with hrs hrn
          subst hrs
          subst hrn
          by_cases hhd : hd = k
          · subst hhd
            refine ⟨c, ?_, Int.le_refl c, ?_⟩
            · simp [subst_lookup]
            · have hnext := build_renaming_next tl (c + 1) rs2 rn2 hrec
              rw [hnext]
              omega
          · have hkne : hd ≠ k := hhd
            have hkt : mem_int k tl = true := by
              simp only [mem_int, Bool.or_eq_true_iff] at hk
              cases hk with
              | inl hdec => exact absurd (of_decide_eq_true hdec) hkne
              | inr h => exact h
            obtain ⟨f, hlook, hcf, hfr⟩ :=
              ih (c + 1) rs2 rn2 hrec hkt
            refine ⟨f, ?_, by omega, ?_⟩
            · rw [subst_lookup_cons_ne hd k (Tyx.tvar c) rs2 hkne, hlook]
            · exact hfr

/-- Extend a candidate assignment by the fresh variables occurring as
    values in a build-renaming substitution.  Consuming `rs` in parallel
    with the quantified-key list keeps duplicate keys harmless: later
    unreachable fresh bindings receive the same candidate value. -/
def extend_renaming (rs ψ θ : Subst) : Subst :=
  match rs with
  | Subst.snil => θ
  | Subst.scons k (Tyx.tvar f) tail =>
      Subst.scons f (rename_apply ψ (Tyx.tvar k)) (extend_renaming tail ψ θ)
  | Subst.scons _ _ tail => extend_renaming tail ψ θ

/-- The extended assignment sends each fresh variable to the candidate
    interpretation of its quantified key. -/
theorem rename_apply_extend_renaming_mem (xs : List Int) (c q f : Int)
    (rs : Subst) (rn : Int) (ψ θ : Subst)
    (hbuild : build_renaming xs c = Renaming.mk_renaming rs rn)
    (hq : mem_int q xs = true)
    (hlook : subst_lookup q rs = some (Tyx.tvar f)) :
    rename_apply (extend_renaming rs ψ θ) (Tyx.tvar f) =
      rename_apply ψ (Tyx.tvar q) := by
  induction xs generalizing c rs rn q f ψ θ with
  | nil =>
      simp only [mem_int] at hq
      nomatch hq
  | cons hd tl ih =>
      cases hrec : build_renaming tl (c + 1) with
      | mk_renaming rs2 rn2 =>
          simp only [build_renaming, hrec] at hbuild
          injection hbuild with hrs hrn
          subst hrs
          subst hrn
          by_cases hhd : hd = q
          · subst hhd
            simp [subst_lookup] at hlook
            subst hlook
            simp [extend_renaming, rename_apply, subst_lookup]
          · have hqne : hd ≠ q := hhd
            have hlook2 : subst_lookup q rs2 = some (Tyx.tvar f) := by
              have h := hlook
              rw [subst_lookup_cons_ne hd q (Tyx.tvar c) rs2 hqne] at h
              exact h
            have hqt : mem_int q tl = true := by
              simp only [mem_int, Bool.or_eq_true_iff] at hq
              cases hq with
              | inl hdec => exact absurd (of_decide_eq_true hdec) hqne
              | inr h => exact h
            have hfresh := build_renaming_fresh tl (c + 1) rs2 rn2 q f hrec hlook2
            have hne : c ≠ f := by omega
            simp only [extend_renaming]
            have hstep : rename_apply
                (Subst.scons c (rename_apply ψ (Tyx.tvar hd))
                  (extend_renaming rs2 ψ θ)) (Tyx.tvar f) =
                rename_apply (extend_renaming rs2 ψ θ) (Tyx.tvar f) := by
              simp only [rename_apply]
              rw [subst_lookup_cons_ne c f _ _ hne]
            rw [hstep]
            exact ih (c + 1) q f rs2 rn2 ψ θ hrec hqt hlook2

/-- The fresh bindings added by `extend_renaming` are invisible below the
    starting counter, so the extended assignment agrees with the old one
    on every old key. -/
theorem rename_apply_extend_renaming_agree_below (xs : List Int) (c v : Int)
    (rs : Subst) (rn : Int) (ψ θ : Subst)
    (hbuild : build_renaming xs c = Renaming.mk_renaming rs rn)
    (hv : v < c) :
    rename_apply (extend_renaming rs ψ θ) (Tyx.tvar v) =
      rename_apply θ (Tyx.tvar v) := by
  induction xs generalizing c rs rn ψ θ with
  | nil =>
      simp only [build_renaming] at hbuild
      injection hbuild with hrs hrn
      subst hrs
      subst hrn
      rfl
  | cons hd tl ih =>
      cases hrec : build_renaming tl (c + 1) with
      | mk_renaming rs2 rn2 =>
          simp only [build_renaming, hrec] at hbuild
          injection hbuild with hrs hrn
          subst hrs
          subst hrn
          have hne : c ≠ v := by omega
          simp only [extend_renaming]
          have hstep : rename_apply
              (Subst.scons c (rename_apply ψ (Tyx.tvar hd))
                (extend_renaming rs2 ψ θ)) (Tyx.tvar v) =
              rename_apply (extend_renaming rs2 ψ θ) (Tyx.tvar v) := by
            simp only [rename_apply]
            rw [subst_lookup_cons_ne c v _ _ hne]
          rw [hstep]
          exact ih (c + 1) rs2 rn2 ψ θ hrec (by omega)

/-- Leaf agreement for the instantiation renaming: on every variable of the
    scheme body, composing the build-renaming with the extended candidate
    assignment gives exactly the candidate instance assignment. -/
theorem rename_apply_extend_renaming_tvar_of_occurs
    (svars : List Int) (body : Tyx) (c : Int) (rs : Subst) (rn : Int)
    (ψ θ θ' : Subst)
    (hbuild : build_renaming svars c = Renaming.mk_renaming rs rn)
    (hb : below c body)
    (hfree : ∀ v, occurs_in v body = true → mem_int v svars = false →
      rename_apply ψ (Tyx.tvar v) = rename_apply θ (Tyx.tvar v))
    (hagree : ∀ v, v < c →
      rename_apply θ (Tyx.tvar v) = rename_apply θ' (Tyx.tvar v))
    (v : Int) (hv : occurs_in v body = true) :
    rename_apply (extend_renaming rs ψ θ') (rename_apply rs (Tyx.tvar v)) =
      rename_apply ψ (Tyx.tvar v) := by
  cases hmem : mem_int v svars with
  | true =>
      obtain ⟨f, hlook, -, -⟩ :=
        build_renaming_lookup_mem svars c v rs rn hbuild hmem
      have hren : rename_apply rs (Tyx.tvar v) = Tyx.tvar f := by
        simp [rename_apply, hlook]
      rw [hren]
      exact rename_apply_extend_renaming_mem svars c v f rs rn ψ θ'
        hbuild hmem hlook
  | false =>
      have hnb : bound_in v rs = false := by
        cases hbnd : bound_in v rs with
        | false => rfl
        | true =>
            have hmem' := build_renaming_keys svars c v rs rn hbuild hbnd
            rw [hmem] at hmem'
            nomatch hmem'
      have hlooknone := not_bound_lookup_none rs v hnb
      have hren : rename_apply rs (Tyx.tvar v) = Tyx.tvar v := by
        simp [rename_apply, hlooknone]
      rw [hren]
      have hvlt : v < c := hb v hv
      have hext := rename_apply_extend_renaming_agree_below svars c v rs rn
        ψ θ' hbuild hvlt
      have hθ : rename_apply θ (Tyx.tvar v) = rename_apply θ' (Tyx.tvar v) :=
        hagree v hvlt
      have hψ : rename_apply ψ (Tyx.tvar v) = rename_apply θ (Tyx.tvar v) :=
        hfree v hv hmem
      calc
        rename_apply (extend_renaming rs ψ θ') (Tyx.tvar v)
            = rename_apply θ' (Tyx.tvar v) := hext
        _ = rename_apply θ (Tyx.tvar v) := hθ.symm
        _ = rename_apply ψ (Tyx.tvar v) := hψ.symm

/-- Pointwise leaf agreement lifts through the homomorphic `rename_apply`
    action: if the composed assignment agrees with `ψ` on the renamed leaf
    of every variable occurring in `t`, it agrees on all of `t`. -/
theorem rename_apply_extend_renaming_comp (rs ψ θ' : Subst) (t : Tyx)
    (hpoint : ∀ v, occurs_in v t = true →
      rename_apply (extend_renaming rs ψ θ') (rename_apply rs (Tyx.tvar v)) =
        rename_apply ψ (Tyx.tvar v)) :
    rename_apply (extend_renaming rs ψ θ') (rename_apply rs t) =
      rename_apply ψ t := by
  refine free_vars.induct
    (motive_1 := fun ts =>
      (∀ v, occurs_in_list v ts = true →
        rename_apply (extend_renaming rs ψ θ') (rename_apply rs (Tyx.tvar v)) =
          rename_apply ψ (Tyx.tvar v)) →
      rename_apply_list (extend_renaming rs ψ θ') (rename_apply_list rs ts) =
        rename_apply_list ψ ts)
    (motive_2 := fun t =>
      (∀ v, occurs_in v t = true →
        rename_apply (extend_renaming rs ψ θ') (rename_apply rs (Tyx.tvar v)) =
          rename_apply ψ (Tyx.tvar v)) →
      rename_apply (extend_renaming rs ψ θ') (rename_apply rs t) =
        rename_apply ψ t)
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
  · intro name args ih h
    simp only [rename_apply, ih h]
  · intro t hvar hlist htuple hfun hcon _
    cases t with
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

/-- Instantiation realizes a candidate scheme instance through the extended
    assignment: the fresh build-renaming variables are interpreted by the
    candidate instance assignment `ψ`, while all old variables keep the
    candidate assignment below the counter. -/
theorem extend_renaming_instantiate_instance
    (svars : List Int) (body : Tyx) (t : Tyx)
    (c : Int) (rs : Subst) (rn : Int) (ψ θ θ' : Subst)
    (hbuild : build_renaming svars c = Renaming.mk_renaming rs rn)
    (hb : below c body)
    (hfree : ∀ v, occurs_in v body = true → mem_int v svars = false →
      rename_apply ψ (Tyx.tvar v) = rename_apply θ (Tyx.tvar v))
    (hbody : rename_apply ψ body = t)
    (hagree : ∀ v, v < c →
      rename_apply θ (Tyx.tvar v) = rename_apply θ' (Tyx.tvar v)) :
    rename_apply (extend_renaming rs ψ θ') (rename_apply rs body) = t := by
  have hcomp := rename_apply_extend_renaming_comp rs ψ θ' body
    (fun v hv => rename_apply_extend_renaming_tvar_of_occurs svars body c rs rn
      ψ θ θ' hbuild hb hfree hagree v hv)
  rw [hcomp, hbody]

/-- A covered scheme instantiation produces a candidate assignment which
    interprets the algorithm's instantiated type as the candidate instance,
    preserves the model of the chronological substitution, and agrees with
    the old assignment below the counter.  This is the variable case of the
    completeness induction. -/
theorem instantiate_covered_instance
    (svars : List Int) (body : Tyx) (csvars : List Int) (cbody : Tyx)
    (t itype : Tyx) (c rn : Int) (rs : Subst) (θ s : Subst)
    (hbuild : build_renaming svars c = Renaming.mk_renaming rs rn)
    (hinst : instantiate (Scheme.mk_scheme svars body) c =
      Inst_result.mk_inst itype rn)
    (hb : below c body)
    (hcov : scheme_cover θ svars body csvars cbody)
    (ht : InstOf csvars cbody t)
    (hs : subst_below c s) (hmodel : models_subst θ s) :
    ∃ θ', rename_apply θ' itype = t ∧ models_subst θ' s ∧
      (∀ v, v < c →
        rename_apply θ' (Tyx.tvar v) = rename_apply θ (Tyx.tvar v)) := by
  obtain ⟨ψ, hfree, hbody⟩ := hcov t ht
  have hitype : itype = rename_apply rs body := by
    simp only [instantiate, hbuild] at hinst
    injection hinst with h1 _
    exact h1.symm
  refine ⟨extend_renaming rs ψ θ, ?_, ?_, ?_⟩
  · rw [hitype]
    exact extend_renaming_instantiate_instance svars body t c rs rn ψ θ θ
      hbuild hb hfree hbody (fun v _ => rfl)
  · apply models_subst_agree_below θ _ s c hs hmodel
    intro v hvlt
    exact (rename_apply_extend_renaming_agree_below svars c v rs rn ψ θ
      hbuild hvlt).symm
  · intro v hvlt
    exact rename_apply_extend_renaming_agree_below svars c v rs rn ψ θ
      hbuild hvlt

/-- A singleton chronological substitution is modeled exactly when the
    finite assignment identifies the key with the bound type. -/
theorem models_subst_singleton (θ : Subst) (x : Int) (ty : Tyx)
    (h : rename_apply θ ty = rename_apply θ (Tyx.tvar x)) :
    models_subst θ (Subst.scons x ty Subst.snil) := by
  intro v
  by_cases hvx : v = x
  · subst v
    have hres : resolve (Tyx.tvar x) (Subst.scons x ty Subst.snil) = ty := by
      simp [resolve, resolve_sn]
    rw [hres]
    exact h
  · have hres : resolve (Tyx.tvar v) (Subst.scons x ty Subst.snil) =
        Tyx.tvar v := by
      rw [resolve_tvar_skip v x ty Subst.snil hvx, resolve_sn]
    rw [hres]

/-- Bottom insertion preserves the model when the new binding is semantically
    justified.  This is the per-step fact behind unifier preservation of
    candidate solutions. -/
theorem models_subst_insert_bottom (θ s : Subst) (x : Int) (ty : Tyx)
    (hmodel : models_subst θ s)
    (hnew : rename_apply θ ty = rename_apply θ (Tyx.tvar x)) :
    models_subst θ (insert_bottom x ty s) := by
  intro v
  have hsingle := models_subst_singleton θ x ty hnew
  have hlift := rename_apply_resolve_of_model θ
    (Subst.scons x ty Subst.snil) hsingle (resolve (Tyx.tvar v) s)
  rw [resolve_compose]
  calc
    rename_apply θ (resolve (resolve (Tyx.tvar v) s)
        (Subst.scons x ty Subst.snil))
        = rename_apply θ (resolve (Tyx.tvar v) s) := hlift
    _ = rename_apply θ (Tyx.tvar v) := hmodel v

/-- Unary generated fuel as a natural number. -/
def fuel_nat : Fuel → Nat
  | Fuel.fz => 0
  | Fuel.fs fp => fuel_nat fp + 1

/-- Build unary fuel from a natural number.  Named apart from the companion
    unifier file's `fuel_of_nat` so the two developments concatenate. -/
def wfuel_of_nat : Nat → Fuel
  | 0 => Fuel.fz
  | n + 1 => Fuel.fs (wfuel_of_nat n)

theorem wfuel_nat_of_nat (n : Nat) : fuel_nat (wfuel_of_nat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wfuel_of_nat, fuel_nat, ih]

theorem wfuel_eq_of_nat (f : Fuel) : f = wfuel_of_nat (fuel_nat f) := by
  induction f with
  | fz => rfl
  | fs fp ih =>
      have e1 : fuel_nat (Fuel.fs fp) = fuel_nat fp + 1 := rfl
      have e2 : wfuel_of_nat (fuel_nat fp + 1) =
          Fuel.fs (wfuel_of_nat (fuel_nat fp)) := rfl
      rw [e1, e2, ← ih]

/-- Solver facts used by the completeness induction.  These are exactly the
    most-general-unifier, fuel-monotonicity, and candidate-solution
    preservation obligations discharged by the separate unifier development;
    they are kept as hypotheses so this file proves the typing-layer
    statements unconditionally under them. -/
structure WCompleteFacts where
  unify_complete : ∀ a b s θ, models_subst θ s →
    rename_apply θ (resolve a s) = rename_apply θ (resolve b s) →
    ∃ n s', unify a b s (wfuel_of_nat n) = some s'
  unify_mono : ∀ a b s n m s', unify a b s (wfuel_of_nat n) = some s' →
    n ≤ m → unify a b s (wfuel_of_nat m) = some s'
  unify_preserves : ∀ f a b s s' θ, unify a b s f = some s' →
    models_subst θ s →
    rename_apply θ (resolve a s) = rename_apply θ (resolve b s) →
    models_subst θ s'
  w_infer_mono : ∀ e ex s c f g wr, w_infer e ex s c f = some wr →
    fuel_nat f ≤ fuel_nat g → w_infer e ex s c g = some wr

/-- An instance of a quantifier-free scheme is the scheme body itself. -/
theorem instof_nil (body t : Tyx) (h : InstOf [] body t) : t = body := by
  obtain ⟨rs, hk, hrw⟩ := h
  have hrs : rs = Subst.snil := by
    induction rs with
    | snil => rfl
    | scons sid sty stail ih =>
        exfalso
        have hb : bound_in sid (Subst.scons sid sty stail) = true := by
          simp [bound_in]
        have hm := hk sid hb
        simp only [mem_int] at hm
        nomatch hm
  rw [hrs, rename_apply_sn] at hrw
  exact hrw.symm

/-- The raw fresh-variable scheme used for a lambda binder covers the
    candidate monomorphic scheme once the fresh counter key is assigned the
    candidate domain. -/
theorem scheme_cover_mono_tvar (θ : Subst) (c : Int) (ta : Tyx) :
    scheme_cover (Subst.scons c ta θ) [] (Tyx.tvar c) [] ta := by
  intro t ht
  have ht' : t = ta := instof_nil ta t ht
  rw [ht']
  refine ⟨Subst.scons c ta θ, ?_, ?_⟩
  · intro v _ _
    rfl
  · simp [rename_apply, subst_lookup]

end Unify
