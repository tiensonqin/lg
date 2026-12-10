/- InstanceProofs.lean — bridge the boolean checkers to their Prop
   meanings and instantiate the generated Op_validity structure with the
   hand-proved per-op theorems. `valid_run op_validity_instance` is then
   the end-to-end invariant preservation theorem with zero sorry. -/

namespace Outliner_v

/-- the generated boolean membership checker decides list membership -/
theorem mem_iff_sl_mem (x : String) (xs : List String) : sl_mem_p x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sl_mem_p]
  | cons h t ih =>
    simp only [sl_mem_p, List.mem_cons, Bool.or_eq_true]
    constructor
    · intro hh
      cases hh with
      | inl heq => exact Or.inl (of_decide_eq_true heq).symm
      | inr hmem => exact Or.inr (ih.mp hmem)
    · intro hh
      cases hh with
      | inl heq =>
        subst heq
        exact Or.inl (by simp)
      | inr hmem => exact Or.inr (ih.mpr hmem)

/-- the generated boolean nodup checker decides list nodup -/
theorem nodup_iff_sl_nodup (xs : List String) : sl_nodup_p xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [sl_nodup_p]
  | cons h t ih =>
    simp only [sl_nodup_p, List.nodup_cons]
    by_cases hm : sl_mem_p h t = true
    · rw [if_pos hm]
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro hnin
      exact absurd ((mem_iff_sl_mem h t).mp hm) hnin
    · rw [if_neg hm]
      rw [ih]
      constructor
      · intro hn
        exact ⟨fun c => hm ((mem_iff_sl_mem h t).mpr c), hn⟩
      · intro hn
        exact hn.2

/-- state_valid on a doc is exactly the nodup invariant the proofs use -/
theorem state_valid_iff (d : Doc) : state_valid d ↔ doc_valid_prop d := by
  unfold state_valid doc_valid_prop doc_valid_p
  exact nodup_iff_sl_nodup (doc_uuids d)

/-- freshness of an insert event is exactly the new uuid's absence -/
theorem fresh_insert_iff (d : Doc) (parent : String) (after2 : Option String) (uuid content : String) :
    op_fresh d (Op.op_insert parent after2 uuid content) ↔ uuid ∉ doc_uuids d := by
  simp only [op_fresh, doc_fresh_p]
  by_cases hm : sl_mem_p uuid (doc_uuids d) = true
  · rw [if_pos hm]
    simp only [Bool.false_eq_true, false_iff]
    exact fun c => c ((mem_iff_sl_mem uuid (doc_uuids d)).mp hm)
  · rw [if_neg hm]
    simp only [true_iff]
    exact fun c => hm ((mem_iff_sl_mem uuid (doc_uuids d)).mpr c)

/-- the instance: every op obligation discharged by the proved theorems -/
def op_validity_instance : Op_validity where
  op_insert := fun d parent after2 uuid content hv hf =>
    (state_valid_iff _).mpr
      (valid_insert d parent after2 uuid content
        ((state_valid_iff _).mp hv)
        ((fresh_insert_iff d parent after2 uuid content).mp hf))
  op_delete := fun d u hv _hf =>
    (state_valid_iff _).mpr (valid_delete d u ((state_valid_iff _).mp hv))
  op_move := fun d u up hv _hf =>
    (state_valid_iff _).mpr (valid_move d u up ((state_valid_iff _).mp hv))
  op_indent := fun d u hv _hf =>
    (state_valid_iff _).mpr (valid_indent d u ((state_valid_iff _).mp hv))
  op_outdent := fun d u hv _hf =>
    (state_valid_iff _).mpr (valid_outdent d u ((state_valid_iff _).mp hv))
  op_save := fun d u content hv _hf =>
    (state_valid_iff _).mpr (valid_save d u content ((state_valid_iff _).mp hv))

/-- THE end-to-end theorem, fully proved on emitter-generated code:
    valid documents stay valid under every well-formed trace. -/
theorem valid_run_proved (d : Doc) (ops : List Op) :
    state_valid d → fresh_trace d ops → state_valid (doc_run d ops) :=
  valid_run op_validity_instance d ops

end Outliner_v
