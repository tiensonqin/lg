/- validity proofs for the GENERATED outliner model -/
namespace Outliner_v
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


/-! ## permutation algebra (generic list facts) -/

theorem perm_middle {α : Type} (a b : List α) (x : α) :
    List.Perm (a ++ x :: b) (x :: (a ++ b)) := by
  induction a with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [List.cons_append]
    exact List.Perm.trans (List.Perm.cons y ih) (List.Perm.swap x y _)

theorem perm_append_comm {α : Type} (a b : List α) :
    List.Perm (a ++ b) (b ++ a) := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append]
    exact List.Perm.trans (List.Perm.cons x ih) (perm_middle b xs x).symm

theorem perm_ab_ba_c {α : Type} (a b c : List α) :
    List.Perm (a ++ (b ++ c)) (b ++ (a ++ c)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right c (perm_append_comm a b)



/-! ## per-edit lemmas -/

/-- swap (move up/down) permutes the uuid multiset. -/
theorem uuidsl_swap_uuid (u : String) (up : Bool) (l : List Node) :
    List.Perm (uuidsl (swap_uuid u up l)) (uuidsl l) := by
  fun_induction swap_uuid u up l with
  | case1 => exact List.Perm.refl _
  | case2 h => exact List.Perm.refl _
  | case3 n1 n2 rest h =>
    simp only [uuidsl_cons]
    exact perm_ab_ba_c _ _ _
  | case4 n1 n2 rest h ih =>
    simp only [uuidsl_cons]
    rw [uuidsl_cons] at ih
    exact List.Perm.append_left (node_uuids n1) ih

/-- indent preserves the uuid sequence EXACTLY: moving n from right
    after prev's subtree to the end of prev's children is the same
    position in depth-first order. -/
theorem uuidsl_indent_edit (u : String) (l : List Node) :
    uuidsl (indent_edit u l) = uuidsl l := by
  fun_induction indent_edit u l with
  | case1 => rfl
  | case2 h => rfl
  | case3 n t h pu pc pcs =>
    simp only [uuidsl_cons]
    rw [node_uuids_eq, node_uuids_eq, nl_append_eq, uuidsl_append]
    simp [uuidsl_cons, uuidsl_nil, List.append_assoc]
  | case4 n1 n2 t h ih =>
    simp only [uuidsl_cons]
    rw [uuidsl_cons] at ih
    rw [ih]



/-- removeUuid yields a sublist of the uuid sequence -/
theorem uuidsl_remove_uuid_sublist (u : String) (l : List Node) :
    List.Sublist (uuidsl (remove_uuid u l)) (uuidsl l) := by
  fun_induction remove_uuid u l with
  | case1 => exact List.Sublist.slnil
  | case2 n ns h =>
    simp only [uuidsl_cons]
    exact List.sublist_append_right _ _
  | case3 n ns h ih =>
    simp only [uuidsl_cons]
    exact List.Sublist.append (List.Sublist.refl _) ih


/-- save preserves the uuid sequence exactly -/
theorem uuidsl_save_edit (u content : String) (l : List Node) :
    uuidsl (save_edit u content l) = uuidsl l := by
  fun_induction save_edit u content l with
  | case1 => rfl
  | case2 nu nc cs ns hu =>
    simp only [uuidsl_cons, node_uuids_eq]
  | case3 nu nc cs ns hu ih =>
    simp only [uuidsl_cons, node_uuids_eq]
    rw [ih]

/-- deepMapList congruence: when f permutes the uuid multiset of every
    sibling list, applying it anywhere in the forest permutes the whole
    forest's uuid multiset. -/
theorem uuidsl_deep_map_list (pred : List Node → Bool) (f : List Node → List Node)
    (hf : ∀ l, List.Perm (uuidsl (f l)) (uuidsl l)) (l : List Node) :
    List.Perm (uuidsl (deep_map_list pred f l)) (uuidsl l) := by
  induction l using deep_map_list.induct (pred__86 := pred)
      (motive_2 := fun n => List.Perm (node_uuids (deep_map_node pred f n)) (node_uuids n)) with
  | case1 a a1 a2 ih =>
    show List.Perm (node_uuids (Node.mk_node a a1 (deep_map_list pred f a2))) (node_uuids (Node.mk_node a a1 a2))
    rw [node_uuids_eq, node_uuids_eq]
    exact List.Perm.cons a ih
  | case2 => exact List.Perm.refl _
  | case3 n ns hpred =>
    have h1 : deep_map_list pred f (n :: ns) = f (n :: ns) := by
      simp [deep_map_list, hpred]
    rw [h1]
    exact hf _
  | case4 n ns hpred ihn ins =>
    have h1 : deep_map_list pred f (n :: ns) = deep_map_node pred f n :: deep_map_list pred f ns := by
      simp [deep_map_list, hpred]
    rw [h1]
    simp only [uuidsl_cons]
    exact List.Perm.append ihn ins

/-- deepMapList congruence for dropping edits -/
theorem uuidsl_deep_map_list_sublist (pred : List Node → Bool) (f : List Node → List Node)
    (hf : ∀ l, (uuidsl (f l)).Sublist (uuidsl l)) (l : List Node) :
    (uuidsl (deep_map_list pred f l)).Sublist (uuidsl l) := by
  induction l using deep_map_list.induct (pred__86 := pred)
      (motive_2 := fun n => (node_uuids (deep_map_node pred f n)).Sublist (node_uuids n)) with
  | case1 a a1 a2 ih =>
    show (node_uuids (Node.mk_node a a1 (deep_map_list pred f a2))).Sublist (node_uuids (Node.mk_node a a1 a2))
    rw [node_uuids_eq, node_uuids_eq]
    exact List.Sublist.cons_cons a ih
  | case2 => exact List.Sublist.refl _
  | case3 n ns hpred =>
    have h1 : deep_map_list pred f (n :: ns) = f (n :: ns) := by
      simp [deep_map_list, hpred]
    rw [h1]
    exact hf _
  | case4 n ns hpred ihn ins =>
    have h1 : deep_map_list pred f (n :: ns) = deep_map_node pred f n :: deep_map_list pred f ns := by
      simp [deep_map_list, hpred]
    rw [h1]
    simp only [uuidsl_cons]
    exact List.Sublist.append ihn ins


/-- find_node/remove_uuid interaction: when unode is found by uuid in the
    list, the flattened uuids are unode's subtree permuted with the rest -/
theorem uuidsl_remove_uuid_of_find (u : String) (l : List Node) (unode : Node)
    (h : find_node u l = some unode) :
    List.Perm (uuidsl l) (node_uuids unode ++ uuidsl (remove_uuid u l)) := by
  induction l with
  | nil => simp [find_node] at h
  | cons n ns ih =>
    unfold find_node at h
    split at h
    · -- head matches
      rename_i hhead
      injection h with h_eq
      subst h_eq
      simp only [uuidsl_cons]
      have hrem : remove_uuid u (n :: ns) = ns := by
        rw [remove_uuid]
        simp [hhead]
      rw [hrem]
    · rename_i hhead
      have hrem : remove_uuid u (n :: ns) = n :: remove_uuid u ns := by
        rw [remove_uuid]
        simp [hhead]
      rw [hrem]
      simp only [uuidsl_cons]
      have ihr := ih h
      exact List.Perm.trans (List.Perm.append_left (node_uuids n) ihr) (perm_ab_ba_c _ _ _).symm

/-- outdent permutes the uuid multiset -/
theorem uuidsl_outdent_edit (u : String) (l : List Node) :
    List.Perm (uuidsl (outdent_edit u l)) (uuidsl l) := by
  fun_induction outdent_edit u l with
  | case1 => exact List.Perm.refl _
  | case2 ns pu pc pcs hu unode hfind =>
    simp only [uuidsl_cons, node_uuids_eq]
    apply List.Perm.cons pu
    have key := uuidsl_remove_uuid_of_find u pcs unode hfind
    apply List.Perm.trans ?_ (List.Perm.append_right (uuidsl ns) key).symm
    simp only [List.append_assoc]
    exact perm_ab_ba_c _ _ _
  | case3 ns pu pc pcs hu hfind =>
    exact List.Perm.refl _
  | case4 ns pu pc pcs hu ih =>
    simp only [uuidsl_cons, node_uuids_eq]
    exact List.Perm.append_left _ ih


/-! ## the insert chain -/

theorem uuidsl_insert_after_uuid (a : String) (x : Node) (l : List Node) :
    List.Perm (uuidsl (insert_after_uuid a x l)) (node_uuids x ++ uuidsl l) := by
  induction l with
  | nil =>
    simp only [insert_after_uuid, uuidsl_cons, uuidsl_nil]
    exact List.Perm.refl _
  | cons n ns ih =>
    simp only [insert_after_uuid]
    split
    · simp only [uuidsl_cons]
      exact perm_ab_ba_c _ _ _
    · simp only [uuidsl_cons]
      exact List.Perm.trans (List.Perm.append_left (node_uuids n) ih) (perm_ab_ba_c _ _ _).symm

/-- insertEdit always inserts exactly xnode, unconditionally. -/
theorem uuidsl_insert_edit (after : Option String) (xnode : Node) (cs : List Node) :
    List.Perm (uuidsl (insert_edit after xnode cs)) (node_uuids xnode ++ uuidsl cs) := by
  unfold insert_edit
  split
  · rename_i a
    dsimp only
    split
    · exact uuidsl_insert_after_uuid _ _ _
    · rw [nl_append_eq, uuidsl_append]
      show List.Perm (uuidsl cs ++ uuidsl [xnode]) (node_uuids xnode ++ uuidsl cs)
      have hsing : uuidsl [xnode] = node_uuids xnode := by
        simp [uuidsl_cons, uuidsl_nil]
      rw [hsing]
      exact perm_append_comm _ _
  · simp only [uuidsl_cons]
    exact List.Perm.refl _

/-- membership in a cons forest decomposes over head subtree and tail -/
theorem mem_uuidsl_cons (t : String) (n : Node) (ns : List Node) :
    t ∈ uuidsl (n :: ns) ↔ t ∈ node_uuids n ∨ t ∈ uuidsl ns := by
  rw [uuidsl_cons]
  rw [List.mem_append]

/-- membership in a node's uuids: either the node's own uuid or a child's -/
theorem mem_node_uuids_gen (t a a1 : String) (a2 : List Node) :
    t ∈ node_uuids (Node.mk_node a a1 a2) ↔ t = a ∨ t ∈ uuidsl a2 := by
  rw [node_uuids_eq]
  simp [List.mem_cons]

/-- when the target is nowhere in the forest, mapChildrenOfL is identity -/
theorem map_children_of_l_id_of_absent (t : String) (f : List Node → List Node) (l : List Node) :
    t ∉ uuidsl l → map_children_of_l t f l = l := by
  apply map_children_of_l.induct (target__99 := t)
    (motive_1 := fun l => t ∉ uuidsl l → map_children_of_l t f l = l)
    (motive_2 := fun n => t ∉ node_uuids n → map_children_of t f n = n)
  · intro a a1 a2 heq hmem
    have heq' : a = t := of_decide_eq_true heq
    exact absurd (by rw [mem_node_uuids_gen]; exact Or.inl heq'.symm) hmem
  · intro a a1 a2 hne ih1 h
    rw [mem_node_uuids_gen] at h
    have h2 : t ∉ uuidsl a2 := fun hh => h (Or.inr hh)
    have ih := ih1 h2
    show map_children_of t f (Node.mk_node a a1 a2) = Node.mk_node a a1 a2
    unfold map_children_of
    simp [hne, ih]
  · intro _
    rfl
  · intro n ns ihn ins h
    rw [mem_uuidsl_cons] at h
    have ihn' := ihn (fun hh => h (Or.inl hh))
    have ins' := ins (fun hh => h (Or.inr hh))
    show map_children_of t f n :: map_children_of_l t f ns = n :: ns
    rw [ihn', ins']

/-- node-level version of the absent lemma -/
theorem map_children_of_id_of_absent (t : String) (f : List Node → List Node) (n : Node) :
    t ∉ node_uuids n → map_children_of t f n = n := by
  apply map_children_of.induct (target__99 := t)
    (motive_1 := fun l => t ∉ uuidsl l → map_children_of_l t f l = l)
    (motive_2 := fun n => t ∉ node_uuids n → map_children_of t f n = n)
  · intro a a1 a2 heq hmem
    have heq' : a = t := of_decide_eq_true heq
    exact absurd (by rw [mem_node_uuids_gen]; exact Or.inl heq'.symm) hmem
  · intro a a1 a2 hne ih1 h
    rw [mem_node_uuids_gen] at h
    have h2 : t ∉ uuidsl a2 := fun hh => h (Or.inr hh)
    have ih := ih1 h2
    show map_children_of t f (Node.mk_node a a1 a2) = Node.mk_node a a1 a2
    unfold map_children_of
    simp [hne, ih]
  · intro _
    rfl
  · intro n ns ihn ins h
    rw [mem_uuidsl_cons] at h
    have ihn' := ihn (fun hh => h (Or.inl hh))
    have ins' := ins (fun hh => h (Or.inr hh))
    show map_children_of t f n :: map_children_of_l t f ns = n :: ns
    rw [ihn', ins']

/-- when the target is present in a nodup forest (so exactly once),
    mapChildrenOfL inserts exactly xs into the uuid multiset -/
theorem map_children_of_l_perm_of_present (t : String) (xs : List String) (f : List Node → List Node)
    (hf : ∀ l, List.Perm (uuidsl (f l)) (xs ++ uuidsl l)) (l : List Node) :
    (uuidsl l).Nodup → t ∈ uuidsl l →
    List.Perm (uuidsl (map_children_of_l t f l)) (xs ++ uuidsl l) := by
  apply map_children_of_l.induct (target__99 := t)
    (motive_1 := fun l => (uuidsl l).Nodup → t ∈ uuidsl l →
      List.Perm (uuidsl (map_children_of_l t f l)) (xs ++ uuidsl l))
    (motive_2 := fun n => (node_uuids n).Nodup → t ∈ node_uuids n →
      List.Perm (node_uuids (map_children_of t f n)) (xs ++ node_uuids n))
  · intro a a1 a2 heq hnodup hmem
    have heq' : a = t := of_decide_eq_true heq
    subst a
    show List.Perm (node_uuids (map_children_of t f (Node.mk_node t a1 a2))) (xs ++ node_uuids (Node.mk_node t a1 a2))
    have hunf : map_children_of t f (Node.mk_node t a1 a2) = Node.mk_node t a1 (f a2) := by
      unfold map_children_of
      simp
    rw [hunf, node_uuids_eq, node_uuids_eq]
    have step := List.Perm.cons t (hf a2)
    exact List.Perm.trans step (perm_middle xs (uuidsl a2) t).symm
  · intro a a1 a2 hne ih1 hnodup hmem
    rw [mem_node_uuids_gen] at hmem
    have htin : t ∈ uuidsl a2 := by
      cases hmem with
      | inl heq2 => subst heq2; simp at hne
      | inr h => exact h
    rw [node_uuids_eq] at hnodup
    rw [List.nodup_cons] at hnodup
    have ih := ih1 hnodup.2 htin
    have hunf : map_children_of t f (Node.mk_node a a1 a2) = Node.mk_node a a1 (map_children_of_l t f a2) := by
      unfold map_children_of
      simp [hne]
    rw [hunf, node_uuids_eq, node_uuids_eq]
    exact List.Perm.trans (List.Perm.cons a ih) (perm_middle xs (uuidsl a2) a).symm
  · intro _ hmem
    exact absurd hmem (by simp [uuidsl_nil])
  · intro n ns ihn ins hnodup hmem
    rw [mem_uuidsl_cons] at hmem
    have hnodup' : (node_uuids n ++ uuidsl ns).Nodup := by
      rw [← uuidsl_cons]
      exact hnodup
    rw [List.nodup_append] at hnodup'
    obtain ⟨hd1, hd2, hdisj⟩ := hnodup'
    have hunf : map_children_of_l t f (n :: ns) = map_children_of t f n :: map_children_of_l t f ns := by
      simp [map_children_of_l]
    rw [hunf]
    simp only [uuidsl_cons]
    cases hmem with
    | inl hn =>
      have htnot : t ∉ uuidsl ns := fun hh => (hdisj t hn t hh) rfl
      have hnode := ihn hd1 hn
      have htail : map_children_of_l t f ns = ns := map_children_of_l_id_of_absent t f ns htnot
      rw [htail]
      rw [← List.append_assoc]
      exact List.Perm.append_right _ hnode
    | inr hns =>
      have htnot : t ∉ node_uuids n := fun hh => (hdisj t hh t hns) rfl
      have hnode : map_children_of t f n = n := map_children_of_id_of_absent t f n htnot
      rw [hnode]
      have htail := ins hd2 hns
      exact List.Perm.trans (List.Perm.append_left (node_uuids n) htail) (perm_ab_ba_c _ _ _)


/-! ## op-level validity preservation -/

/-- the validity invariant on generated docs -/
def doc_valid_prop (d : Doc) : Prop := (doc_uuids d).Nodup

/-- move preserves validity: permutation preserves Nodup. -/
theorem valid_move (d : Doc) (u : String) (up : Bool) (h : doc_valid_prop d) :
    doc_valid_prop (doc_move d u up) := by
  unfold doc_valid_prop doc_move doc_uuids at *
  match d with
  | Doc.mk_doc rs =>
    simp only [doc_uuids] at *
    have perm := uuidsl_deep_map_list (fun ns => has_uuid u ns) (fun ns => swap_uuid u up ns)
      (fun l => uuidsl_swap_uuid u up l) rs
    exact (List.Perm.nodup_iff perm).mpr h


/-- indent preserves validity — the uuid sequence is literally unchanged -/
theorem valid_indent (d : Doc) (u : String) (h : doc_valid_prop d) :
    doc_valid_prop (doc_indent d u) := by
  unfold doc_valid_prop at *
  match d with
  | Doc.mk_doc rs =>
    simp only [doc_uuids] at *
    have perm := uuidsl_deep_map_list (fun ns => has_uuid u ns) (fun ns => indent_edit u ns)
      (fun l => List.Perm.of_eq (uuidsl_indent_edit u l)) rs
    exact (List.Perm.nodup_iff perm).mpr h

/-- outdent preserves validity -/
theorem valid_outdent (d : Doc) (u : String) (h : doc_valid_prop d) :
    doc_valid_prop (doc_outdent d u) := by
  unfold doc_valid_prop at *
  match d with
  | Doc.mk_doc rs =>
    simp only [doc_uuids] at *
    have perm := uuidsl_deep_map_list (fun ns => has_parent_of u ns) (fun ns => outdent_edit u ns)
      (fun l => uuidsl_outdent_edit u l) rs
    exact (List.Perm.nodup_iff perm).mpr h

/-- delete preserves validity: a sublist of a nodup sequence is nodup -/
theorem valid_delete (d : Doc) (u : String) (h : doc_valid_prop d) :
    doc_valid_prop (doc_delete d u) := by
  unfold doc_valid_prop at *
  match d with
  | Doc.mk_doc rs =>
    simp only [doc_uuids] at *
    have sub := uuidsl_deep_map_list_sublist (fun ns => has_uuid u ns) (fun ns => remove_uuid u ns)
      (fun l => uuidsl_remove_uuid_sublist u l) rs
    exact List.Sublist.nodup sub h

/-- save preserves validity — the uuid sequence is unchanged -/
theorem valid_save (d : Doc) (u content : String) (h : doc_valid_prop d) :
    doc_valid_prop (doc_save d u content) := by
  unfold doc_valid_prop at *
  match d with
  | Doc.mk_doc rs =>
    simp only [doc_uuids] at *
    have perm := uuidsl_deep_map_list (fun ns => has_uuid u ns) (fun ns => save_edit u content ns)
      (fun l => List.Perm.of_eq (uuidsl_save_edit u content l)) rs
    exact (List.Perm.nodup_iff perm).mpr h

/-- doc_uuids of a literal doc is the forest scan — definitional -/
theorem doc_uuids_mk (rs : List Node) : doc_uuids (Doc.mk_doc rs) = uuidsl rs := rfl

/-- insert with a fresh uuid preserves validity -/
theorem valid_insert (d : Doc) (parent : String) (after : Option String) (uuid content : String)
    (hv : doc_valid_prop d) (hfresh : uuid ∉ doc_uuids d) :
    doc_valid_prop (doc_insert d parent after uuid content) := by
  cases d with
  | mk_doc rs =>
    have huu : ∀ x, doc_uuids (Doc.mk_doc x) = uuidsl x := fun x => rfl
    have hvin : doc_valid_prop (Doc.mk_doc rs) = ((uuidsl rs).Nodup) := rfl
    rw [hvin] at hv
    rw [huu rs] at hfresh
    by_cases hroot : parent = root_uuid
    · subst parent
      have hres : doc_insert (Doc.mk_doc rs) root_uuid after uuid content =
          Doc.mk_doc (insert_edit after (Node.mk_node uuid content []) rs) := by
        simp [doc_insert]
      rw [hres, doc_valid_prop, huu]
      have perm := uuidsl_insert_edit after (Node.mk_node uuid content []) rs
      have hxu : node_uuids (Node.mk_node uuid content []) = [uuid] := by
        rw [node_uuids_eq]
        simp [uuidsl_nil]
      rw [hxu] at perm
      have hn : (uuid :: uuidsl rs).Nodup := by
        rw [List.nodup_cons]
        exact ⟨hfresh, hv⟩
      exact (List.Perm.nodup_iff perm).mpr hn
    · have hres : doc_insert (Doc.mk_doc rs) parent after uuid content =
          Doc.mk_doc (map_children_of_l parent (fun cs => insert_edit after (Node.mk_node uuid content []) cs) rs) := by
        simp [doc_insert, hroot]
      rw [hres, doc_valid_prop, huu]
      by_cases hpresent : parent ∈ uuidsl rs
      · have perm := map_children_of_l_perm_of_present parent [uuid]
          (fun cs => insert_edit after (Node.mk_node uuid content []) cs)
          (fun l => by
            have h := uuidsl_insert_edit after (Node.mk_node uuid content []) l
            have hxu : node_uuids (Node.mk_node uuid content []) = [uuid] := by
              rw [node_uuids_eq]
              simp [uuidsl_nil]
            rw [hxu] at h
            exact h)
          rs hv hpresent
        have hn : (uuid :: uuidsl rs).Nodup := by
          rw [List.nodup_cons]
          exact ⟨hfresh, hv⟩
        exact (List.Perm.nodup_iff perm).mpr hn
      · have hid : map_children_of_l parent (fun cs => insert_edit after (Node.mk_node uuid content []) cs) rs = rs :=
          map_children_of_l_id_of_absent parent _ rs hpresent
        rw [hid]
        exact hv

/-- freshness side condition: insert events must supply uuids fresh in
    the current state; all other events are unconstrained -/
def op_fresh_in (d : Doc) (o : Op) : Prop :=
  match o with
  | Op.op_insert _ _ uuid _ => uuid ∉ doc_uuids d
  | _ => True

/-- THE key safety theorem: every single step preserves validity -/
theorem valid_step (d : Doc) (o : Op) (hv : doc_valid_prop d) (hf : op_fresh_in d o) :
    doc_valid_prop (doc_step d o) := by
  match o with
  | Op.op_insert parent after uuid content =>
    exact valid_insert d parent after uuid content hv hf
  | Op.op_delete u => exact valid_delete d u hv
  | Op.op_move u up => exact valid_move d u up hv
  | Op.op_indent u => exact valid_indent d u hv
  | Op.op_outdent u => exact valid_outdent d u hv
  | Op.op_save u content => exact valid_save d u content hv

/-- freshness of a whole trace: each insert is fresh in the state it runs in -/
def fresh_trace : Doc → List Op → Prop
  | _, [] => True
  | d, o :: ops => op_fresh_in d o ∧ fresh_trace (doc_step d o) ops

/-- THE state machine theorem: valid documents stay valid under every
    well-formed trace — no cycles, no orphans, no duplicated blocks,
    no dangling references, ever. -/
theorem valid_run (d : Doc) (ops : List Op) :
    doc_valid_prop d → fresh_trace d ops → doc_valid_prop (doc_run d ops) := by
  induction ops generalizing d with
  | nil => intro hv _; exact hv
  | cons o ops ih =>
    intro hv hf
    unfold fresh_trace at hf
    have hstep : doc_valid_prop (doc_step d o) := valid_step d o hv hf.1
    exact ih (doc_step d o) hstep hf.2

end Outliner_v
