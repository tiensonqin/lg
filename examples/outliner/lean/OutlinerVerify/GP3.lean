namespace Outliner_v

-- the uuid multiset unfolds over append
theorem sl_append_nil (x : List String) : sl_append x [] = x := by
  induction x with
  | nil => rfl
  | cons h t ih => simp [sl_append, ih]

theorem uuidsl_append (a b : List Node) :
    uuidsl (a ++ b) = sl_append (uuidsl a) (uuidsl b) := by
  induction a with
  | nil => simp [uuidsl]
  | cons h t ih =>
    simp only [List.cons_append, uuidsl]
    rw [ih]
    sorry

end Outliner_v
