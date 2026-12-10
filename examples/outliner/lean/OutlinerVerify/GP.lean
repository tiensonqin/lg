/- validity proofs for the GENERATED outliner model -/
namespace Outliner_v

/-! ## bridge lemmas: user-defined appends are builtin append -/

theorem sl_append_eq (a b : List String) : sl_append a b = a ++ b := by
  induction a with
  | nil => rfl
  | cons h t ih => simp [sl_append, ih]

theorem nl_append_eq (xs : List Node) (x : Node) : nl_append xs x = xs ++ [x] := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp [nl_append, ih]

/-! ## uuid multiset algebra -/

theorem node_uuids_eq (u c : String) (cs : List Node) :
    node_uuids (Node.mk_node u c cs) = u :: uuidsl cs := rfl

theorem uuidsl_nil : uuidsl [] = [] := rfl

theorem uuidsl_cons (n : Node) (ns : List Node) :
    uuidsl (n :: ns) = node_uuids n ++ uuidsl ns := by
  simp [uuidsl, sl_append_eq]

theorem uuidsl_append (a b : List Node) :
    uuidsl (a ++ b) = uuidsl a ++ uuidsl b := by
  induction a with
  | nil => simp [uuidsl_nil]
  | cons h t ih => simp [uuidsl_cons, ih, List.append_assoc]

end Outliner_v
