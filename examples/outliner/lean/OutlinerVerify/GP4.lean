namespace Outliner_v

-- KEY FEASIBILITY TEST: does fun_induction work on generated code?
theorem indent_edit_preserves_uuids_shape (u : String) (l : List Node) :
    uuidsl (indent_edit u l) = uuidsl l := by
  fun_induction indent_edit u l with
  | case1 => rfl
  | case2 => sorry
  | case3 => sorry
  | case4 => sorry

end Outliner_v
