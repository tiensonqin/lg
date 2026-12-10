namespace Outliner_v
theorem probe (u : String) (up : Bool) (l : List Node) :
    List.Perm (uuidsl (swap_uuid u up l)) (uuidsl l) := by
  fun_induction swap_uuid u up l with
  | case1 => trace_state; sorry
  | case2 => trace_state; sorry
  | case3 => trace_state; sorry
  | case4 => trace_state; sorry
end Outliner_v
