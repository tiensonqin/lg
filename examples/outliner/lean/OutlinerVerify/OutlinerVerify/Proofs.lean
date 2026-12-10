/-
Proofs.lean — invariant preservation for the outliner state machine.

Proof architecture:
  1. generic permutation utilities (self-contained, no batteries)
  2. bridging lemmas: uuidsL distributes over append, node uuid lists
  3. per-edit lemmas: how each sibling-list edit transforms the uuid
     multiset — indent is a pure EQUALITY (depth-first order is exact),
     swap/outdent are permutations, removal is a sublist
  4. deepMapList congruence: an edit applied anywhere in the forest
     transforms the whole forest's uuids the same way
  5. op-level preservation theorems composed into the state machine
-/
import OutlinerVerify.Core

namespace Outliner

/-! ## generic permutation utilities -/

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

/-! ## bridging lemmas -/

theorem Node.uuidsL_append (a b : List Node) :
    uuidsL (a ++ b) = uuidsL a ++ uuidsL b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [uuidsL, ih, List.append_assoc]

theorem Node.uuidsL_eq_flatten_map (l : List Node) :
    uuidsL l = (l.map uuids).flatten := by
  induction l with
  | nil => rfl
  | cons n ns ih => simp [uuidsL, ih]

/-- a node's own uuid list is its uuid prepended to its child sequence's -/
theorem Node.uuids_eq (pu : String) (pc : String) (pcs : List Node) :
    Node.uuids ⟨pu, pc, pcs⟩ = pu :: Node.uuidsL pcs := by
  simp [Node.uuids, Node.uuidsL_eq_flatten_map]

/-! ## per-edit lemmas -/

/-- swap (move up/down) permutes the uuid multiset. -/
theorem uuidsL_swapUuid (u : String) (up : Bool) (l : List Node) :
    List.Perm (Node.uuidsL (swapUuid u up l)) (Node.uuidsL l) := by
  fun_induction swapUuid u up l with
  | case1 => exact List.Perm.refl _
  | case2 n1 n2 rest h =>
    show List.Perm (n2.uuids ++ (n1.uuids ++ Node.uuidsL rest)) (n1.uuids ++ (n2.uuids ++ Node.uuidsL rest))
    exact perm_ab_ba_c _ _ _
  | case3 n1 n2 rest h ih =>
    show List.Perm (n1.uuids ++ Node.uuidsL (swapUuid u up (n2 :: rest))) (n1.uuids ++ (n2.uuids ++ Node.uuidsL rest))
    exact List.Perm.append_left n1.uuids ih
  | case4 l h1 h2 => exact List.Perm.refl _

/-- indent preserves the uuid sequence EXACTLY: moving n from right
    after prev's subtree to the end of prev's children is the same
    position in depth-first order. -/
theorem uuidsL_indentEdit (u : String) (l : List Node) :
    Node.uuidsL (indentEdit u l) = Node.uuidsL l := by
  fun_induction indentEdit u l with
  | case1 => rfl
  | case2 n2 rest hu a a1 a2 =>
    show (Node.uuids ⟨a, a1, a2 ++ [n2]⟩ ++ Node.uuidsL rest) = (Node.uuids ⟨a, a1, a2⟩ ++ (n2.uuids ++ Node.uuidsL rest))
    rw [Node.uuids_eq, Node.uuids_eq, Node.uuidsL_append]
    simp [Node.uuidsL, List.append_assoc]
  | case3 n1 n2 rest h ih =>
    show n1.uuids ++ Node.uuidsL (indentEdit u (n2 :: rest)) = n1.uuids ++ (n2.uuids ++ Node.uuidsL rest)
    rw [ih]
    rfl
  | case4 l h => rfl

/-- deepMapList congruence: when f permutes the uuid multiset of every
    sibling list, applying it anywhere in the forest permutes the whole
    forest's uuid multiset. Mutual induction over the forest. -/
theorem uuidsL_deepMapList (pred : List Node → Bool) (f : List Node → List Node)
    (hf : ∀ l, List.Perm (Node.uuidsL (f l)) (Node.uuidsL l)) (l : List Node) :
    List.Perm (Node.uuidsL (deepMapList pred f l)) (Node.uuidsL l) := by
  induction l using deepMapList.induct (pred := pred)
      (motive_2 := fun n => List.Perm (Node.uuids (deepMapNode pred f n)) (Node.uuids n)) with
  | case1 a a1 a2 ih =>
    show List.Perm (Node.uuids ⟨a, a1, deepMapList pred f a2⟩) (Node.uuids ⟨a, a1, a2⟩)
    rw [Node.uuids_eq, Node.uuids_eq]
    exact List.Perm.cons a ih
  | case2 => exact List.Perm.refl _
  | case3 n ns hpred =>
    have : deepMapList pred f (n :: ns) = f (n :: ns) := by
      simp [deepMapList, hpred]
    rw [this]
    exact hf _
  | case4 n ns hpred ihn ins =>
    have : deepMapList pred f (n :: ns) = deepMapNode pred f n :: deepMapList pred f ns := by
      simp [deepMapList, hpred]
    rw [this]
    show List.Perm (Node.uuids (deepMapNode pred f n) ++ Node.uuidsL (deepMapList pred f ns)) (n.uuids ++ Node.uuidsL ns)
    exact List.Perm.append ihn ins

/-- find?/removeUuid interaction: when unode is found by uuid in the list,
    the flattened uuids are unode's subtree permuted with the remainder. -/
theorem uuidsL_removeUuid_of_find (u : String) (l : List Node) (unode : Node)
    (h : l.find? (fun x => x.uuid = u) = some unode) :
    List.Perm (Node.uuidsL l) (unode.uuids ++ Node.uuidsL (removeUuid u l)) := by
  induction l with
  | nil => simp at h
  | cons n ns ih =>
    simp only [List.find?] at h
    split at h
    · -- head matches: n = unode
      rename_i hhead
      injection h with h_eq
      subst h_eq
      show List.Perm (n.uuids ++ Node.uuidsL ns) (n.uuids ++ Node.uuidsL (removeUuid u (n :: ns)))
      have hu : n.uuid = u := of_decide_eq_true hhead
      have hrem : removeUuid u (n :: ns) = ns := by
        rw [removeUuid]
        simp [hu]
      rw [hrem]
    · -- head doesn't match
      rename_i hhead
      have hu : ¬ n.uuid = u := by
        intro hcon
        simp [hcon] at hhead
      have hrem : removeUuid u (n :: ns) = n :: removeUuid u ns := by
        rw [removeUuid]
        simp [hu]
      rw [hrem]
      show List.Perm (n.uuids ++ Node.uuidsL ns) (unode.uuids ++ (n.uuids ++ Node.uuidsL (removeUuid u ns)))
      have ihr := ih h
      exact List.Perm.trans (List.Perm.append_left n.uuids ihr) (perm_ab_ba_c _ _ _).symm

/-- outdent permutes the uuid multiset: the u-node leaves its parent's
    children and reappears right after the parent — pure rearrangement. -/
theorem uuidsL_outdentEdit (u : String) (l : List Node) :
    List.Perm (Node.uuidsL (outdentEdit u l)) (Node.uuidsL l) := by
  fun_induction outdentEdit u l with
  | case1 => exact List.Perm.refl _
  | case2 ns a a1 a2 hu unode hfind =>
    -- fired: result ⟨a,a1,removeUuid u a2⟩ :: unode :: ns
    show List.Perm
      (Node.uuids ⟨a, a1, removeUuid u a2⟩ ++ (unode.uuids ++ Node.uuidsL ns))
      (Node.uuids ⟨a, a1, a2⟩ ++ Node.uuidsL ns)
    rw [Node.uuids_eq, Node.uuids_eq]
    have key := uuidsL_removeUuid_of_find u a2 unode hfind
    -- key : Perm (uuidsL a2) (unode.uuids ++ uuidsL (removeUuid u a2))
    simp only [List.cons_append]
    apply List.Perm.cons a
    -- uuidsL(rem) ++ (unode.uuids ++ R) ~ uuidsL a2 ++ R
    apply List.Perm.trans ?_ (List.Perm.append_right (Node.uuidsL ns) key).symm
    -- uuidsL(rem) ++ (unode.uuids ++ R) ~ (unode.uuids ++ uuidsL(rem)) ++ R
    simp only [List.append_assoc]
    exact perm_ab_ba_c _ _ _
  | case3 ns a a1 a2 hu hfind =>
    -- impossible branch (find? none but hasUuid true) — identity anyway
    exact List.Perm.refl _
  | case4 ns a a1 a2 hu ih =>
    show List.Perm (Node.uuids ⟨a, a1, a2⟩ ++ Node.uuidsL (outdentEdit u ns)) (Node.uuids ⟨a, a1, a2⟩ ++ Node.uuidsL ns)
    exact List.Perm.append_left _ ih

/-- removal only drops elements: the remaining uuid sequence is a
    sublist of the original. -/
theorem uuidsL_removeUuid_sublist (u : String) (l : List Node) :
    (Node.uuidsL (removeUuid u l)).Sublist (Node.uuidsL l) := by
  fun_induction removeUuid u l with
  | case1 => exact List.Sublist.slnil
  | case2 n ns h =>
    -- dropped the head node with its whole subtree: remainder is a suffix
    show (Node.uuidsL ns).Sublist (n.uuids ++ Node.uuidsL ns)
    exact List.sublist_append_right _ _
  | case3 n ns h ih =>
    show (n.uuids ++ Node.uuidsL (removeUuid u ns)).Sublist (n.uuids ++ Node.uuidsL ns)
    exact List.Sublist.append (List.Sublist.refl _) ih

/-- deepMapList congruence for dropping edits: when f yields a sublist
    of uuids on every list, the forest-wide application does too. -/
theorem uuidsL_deepMapList_sublist (pred : List Node → Bool) (f : List Node → List Node)
    (hf : ∀ l, (Node.uuidsL (f l)).Sublist (Node.uuidsL l)) (l : List Node) :
    (Node.uuidsL (deepMapList pred f l)).Sublist (Node.uuidsL l) := by
  induction l using deepMapList.induct (pred := pred)
      (motive_2 := fun n => (Node.uuids (deepMapNode pred f n)).Sublist (Node.uuids n)) with
  | case1 a a1 a2 ih =>
    show (Node.uuids ⟨a, a1, deepMapList pred f a2⟩).Sublist (Node.uuids ⟨a, a1, a2⟩)
    rw [Node.uuids_eq, Node.uuids_eq]
    exact List.Sublist.cons_cons a ih
  | case2 => exact List.Sublist.refl _
  | case3 n ns hpred =>
    have : deepMapList pred f (n :: ns) = f (n :: ns) := by
      simp [deepMapList, hpred]
    rw [this]
    exact hf _
  | case4 n ns hpred ihn ins =>
    have : deepMapList pred f (n :: ns) = deepMapNode pred f n :: deepMapList pred f ns := by
      simp [deepMapList, hpred]
    rw [this]
    show (Node.uuids (deepMapNode pred f n) ++ Node.uuidsL (deepMapList pred f ns)).Sublist (n.uuids ++ Node.uuidsL ns)
    exact List.Sublist.append ihn ins

/-! ## op-level preservation -/

/-- move preserves validity: permutation preserves Nodup. -/
theorem valid_move (d : Doc) (u : String) (up : Bool) (h : d.valid) :
    (d.move u up).valid := by
  unfold Doc.valid Doc.move Doc.uuids at *
  have perm := uuidsL_deepMapList (hasUuid u) (swapUuid u up) (fun l => uuidsL_swapUuid u up l) d.roots
  exact (List.Perm.nodup_iff perm).mpr h

/-- indent preserves validity — the uuid sequence is literally unchanged. -/
theorem valid_indent (d : Doc) (u : String) (h : d.valid) :
    (d.indent u).valid := by
  unfold Doc.valid Doc.indent Doc.uuids at *
  have perm := uuidsL_deepMapList (hasUuid u) (indentEdit u)
    (fun l => List.Perm.of_eq (uuidsL_indentEdit u l)) d.roots
  exact (List.Perm.nodup_iff perm).mpr h

/-- outdent preserves validity: permutation preserves Nodup. -/
theorem valid_outdent (d : Doc) (u : String) (h : d.valid) :
    (d.outdent u).valid := by
  unfold Doc.valid Doc.outdent Doc.uuids at *
  have perm := uuidsL_deepMapList (hasParentOf u) (outdentEdit u) (fun l => uuidsL_outdentEdit u l) d.roots
  exact (List.Perm.nodup_iff perm).mpr h

/-- delete preserves validity: sublists of nodup sequences are nodup. -/
theorem valid_delete (d : Doc) (u : String) (h : d.valid) :
    (d.delete u).valid := by
  unfold Doc.valid Doc.delete Doc.uuids at *
  have sub := uuidsL_deepMapList_sublist (hasUuid u) (removeUuid u) (fun l => uuidsL_removeUuid_sublist u l) d.roots
  exact List.Sublist.nodup sub h

/-- save preserves validity: it changes no uuids at all. -/
theorem uuidsL_saveEdit (u content : String) (l : List Node) :
    Node.uuidsL (saveEdit u content l) = Node.uuidsL l := by
  fun_induction saveEdit u content l with
  | case1 => rfl
  | case2 oc pcs ns =>
    simp [Node.uuidsL, Node.uuids]
  | case3 uuid2 oc pcs ns h ih =>
    show Node.uuidsL (⟨uuid2, oc, pcs⟩ :: saveEdit u content ns) = Node.uuidsL (⟨uuid2, oc, pcs⟩ :: ns)
    show Node.uuids ⟨uuid2, oc, pcs⟩ ++ Node.uuidsL (saveEdit u content ns) = Node.uuids ⟨uuid2, oc, pcs⟩ ++ Node.uuidsL ns
    rw [ih]

theorem valid_save (d : Doc) (u content : String) (h : d.valid) :
    (d.save u content).valid := by
  unfold Doc.valid Doc.save Doc.uuids at *
  have perm := uuidsL_deepMapList (hasUuid u) (saveEdit u content)
    (fun l => List.Perm.of_eq (uuidsL_saveEdit u content l)) d.roots
  exact (List.Perm.nodup_iff perm).mpr h

/-! ## insert chain -/

/-- insertAfterUuid always inserts: the uuid multiset gains exactly the
    inserted subtree. -/
theorem uuidsL_insertAfterUuid (a : String) (x : Node) (l : List Node) :
    List.Perm (Node.uuidsL (insertAfterUuid a x l)) (x.uuids ++ Node.uuidsL l) := by
  induction l with
  | nil =>
    show List.Perm (x.uuids ++ Node.uuidsL []) (x.uuids ++ Node.uuidsL [])
    exact List.Perm.refl _
  | cons n ns ih =>
    simp only [insertAfterUuid]
    split
    · -- fired: n :: x :: ns
      show List.Perm (n.uuids ++ (x.uuids ++ Node.uuidsL ns)) (x.uuids ++ (n.uuids ++ Node.uuidsL ns))
      exact perm_ab_ba_c _ _ _
    · -- recurse
      show List.Perm (n.uuids ++ Node.uuidsL (insertAfterUuid a x ns)) (x.uuids ++ (n.uuids ++ Node.uuidsL ns))
      exact List.Perm.trans (List.Perm.append_left n.uuids ih) (perm_ab_ba_c _ _ _).symm

/-- insertEdit always inserts exactly xnode, unconditionally. -/
theorem uuidsL_insertEdit (after : Option String) (xnode : Node) (cs : List Node) :
    List.Perm (Node.uuidsL (insertEdit after xnode cs)) (xnode.uuids ++ Node.uuidsL cs) := by
  unfold insertEdit
  split
  · exact List.Perm.refl _
  · split
    · exact uuidsL_insertAfterUuid _ _ _
    · -- fallback append: cs ++ [xnode]
      show List.Perm (Node.uuidsL (cs ++ [xnode])) (xnode.uuids ++ Node.uuidsL cs)
      rw [Node.uuidsL_append]
      show List.Perm (Node.uuidsL cs ++ (xnode.uuids ++ Node.uuidsL [])) (xnode.uuids ++ Node.uuidsL cs)
      simp only [Node.uuidsL, List.append_nil]
      exact perm_append_comm _ _

/-- membership in a cons forest decomposes over head subtree and tail -/
theorem mem_uuidsL_cons (t : String) (n : Node) (ns : List Node) :
    t ∈ Node.uuidsL (n :: ns) ↔ t ∈ n.uuids ∨ t ∈ Node.uuidsL ns := by
  show t ∈ n.uuids ++ Node.uuidsL ns ↔ _
  rw [List.mem_append]

/-- membership in a node's uuids: either the node's own uuid or a child's -/
theorem mem_node_uuids (t a a1 : String) (a2 : List Node) :
    t ∈ Node.uuids ⟨a, a1, a2⟩ ↔ t = a ∨ t ∈ Node.uuidsL a2 := by
  rw [Node.uuids_eq]
  simp [List.mem_cons]

/-- when the target is nowhere in the forest, mapChildrenOfL is identity -/
theorem mapChildrenOfL_id_of_absent (t : String) (f : List Node → List Node) (l : List Node) :
    t ∉ Node.uuidsL l → mapChildrenOfL t f l = l := by
  apply mapChildrenOfL.induct (target := t)
    (motive_1 := fun l => t ∉ Node.uuidsL l → mapChildrenOfL t f l = l)
    (motive_2 := fun n => t ∉ n.uuids → mapChildrenOf t f n = n)
  · -- node whose uuid IS the target: vacuous, t is trivially present
    intro a a1 h
    exact absurd (by rw [mem_node_uuids]; exact Or.inl rfl) h
  · -- node no match: recurse into children
    intro a a1 a2 hne ih1 h
    rw [mem_node_uuids] at h
    have h2 : t ∉ Node.uuidsL a2 := fun hh => h (Or.inr hh)
    have ih := ih1 h2
    show mapChildrenOf t f ⟨a, a1, a2⟩ = ⟨a, a1, a2⟩
    unfold mapChildrenOf
    simp [hne, ih]
  · intro _
    rfl
  · intro n ns ihn ins h
    rw [mem_uuidsL_cons] at h
    have ihn' := ihn (fun hh => h (Or.inl hh))
    have ins' := ins (fun hh => h (Or.inr hh))
    show mapChildrenOf t f n :: mapChildrenOfL t f ns = n :: ns
    rw [ihn', ins']

/-- node-level version of the absent lemma -/
theorem mapChildrenOf_id_of_absent (t : String) (f : List Node → List Node) (n : Node) :
    t ∉ n.uuids → mapChildrenOf t f n = n := by
  apply mapChildrenOf.induct (target := t)
    (motive_1 := fun l => t ∉ Node.uuidsL l → mapChildrenOfL t f l = l)
    (motive_2 := fun n => t ∉ n.uuids → mapChildrenOf t f n = n)
  · intro a a1 h
    exact absurd (by rw [mem_node_uuids]; exact Or.inl rfl) h
  · intro a a1 a2 hne ih1 h
    rw [mem_node_uuids] at h
    have h2 : t ∉ Node.uuidsL a2 := fun hh => h (Or.inr hh)
    have ih := ih1 h2
    show mapChildrenOf t f ⟨a, a1, a2⟩ = ⟨a, a1, a2⟩
    unfold mapChildrenOf
    simp [hne, ih]
  · intro _
    rfl
  · intro n ns ihn ins h
    rw [mem_uuidsL_cons] at h
    have ihn' := ihn (fun hh => h (Or.inl hh))
    have ins' := ins (fun hh => h (Or.inr hh))
    show mapChildrenOf t f n :: mapChildrenOfL t f ns = n :: ns
    rw [ihn', ins']

/-- when the target is present in a nodup forest (so exactly once),
    mapChildrenOfL inserts exactly xs into the uuid multiset -/
theorem mapChildrenOfL_perm_of_present (t : String) (xs : List String) (f : List Node → List Node)
    (hf : ∀ l, List.Perm (Node.uuidsL (f l)) (xs ++ Node.uuidsL l)) (l : List Node) :
    (Node.uuidsL l).Nodup → t ∈ Node.uuidsL l →
    List.Perm (Node.uuidsL (mapChildrenOfL t f l)) (xs ++ Node.uuidsL l) := by
  apply mapChildrenOfL.induct (target := t)
    (motive_1 := fun l => (Node.uuidsL l).Nodup → t ∈ Node.uuidsL l →
      List.Perm (Node.uuidsL (mapChildrenOfL t f l)) (xs ++ Node.uuidsL l))
    (motive_2 := fun n => (n.uuids).Nodup → t ∈ n.uuids →
      List.Perm (Node.uuids (mapChildrenOf t f n)) (xs ++ n.uuids))
  · -- node whose uuid IS the target: f fires on its children here
    intro a a1 hnodup hmem
    show List.Perm (Node.uuids (mapChildrenOf t f ⟨t, a, a1⟩)) (xs ++ Node.uuids ⟨t, a, a1⟩)
    have hunf : mapChildrenOf t f ⟨t, a, a1⟩ = ⟨t, a, f a1⟩ := by
      unfold mapChildrenOf; simp
    rw [hunf, Node.uuids_eq, Node.uuids_eq]
    -- goal: Perm (t :: uuidsL (f a1)) (xs ++ (t :: uuidsL a1))
    have step := List.Perm.cons t (hf a1)
    exact List.Perm.trans step (perm_middle xs (Node.uuidsL a1) t).symm
  · -- node no match: target lives in the children
    intro a a1 a2 hne ih1 hnodup hmem
    rw [mem_node_uuids] at hmem
    have htin : t ∈ Node.uuidsL a2 := by
      cases hmem with
      | inl heq => exact absurd heq.symm hne
      | inr h => exact h
    rw [Node.uuids_eq] at hnodup
    rw [List.nodup_cons] at hnodup
    have ih := ih1 hnodup.2 htin
    have hunf : mapChildrenOf t f ⟨a, a1, a2⟩ = ⟨a, a1, mapChildrenOfL t f a2⟩ := by
      unfold mapChildrenOf; simp [hne]
    rw [hunf, Node.uuids_eq, Node.uuids_eq]
    exact List.Perm.trans (List.Perm.cons a ih) (perm_middle xs (Node.uuidsL a2) a).symm
  · -- empty list: membership is impossible
    intro _ hmem
    exact absurd hmem (by simp [Node.uuidsL])
  · -- cons: the target is in exactly one side (nodup gives disjointness)
    intro n ns ihn ins hnodup hmem
    rw [mem_uuidsL_cons] at hmem
    have hnodup' : (n.uuids ++ Node.uuidsL ns).Nodup := hnodup
    rw [List.nodup_append] at hnodup' 
    obtain ⟨hd1, hd2, hdisj⟩ := hnodup'
    show List.Perm (Node.uuids (mapChildrenOf t f n) ++ Node.uuidsL (mapChildrenOfL t f ns)) (xs ++ (n.uuids ++ Node.uuidsL ns))
    cases hmem with
    | inl hn =>
      -- target in the head node; absent from the tail
      have htnot : t ∉ Node.uuidsL ns := fun hh => (hdisj t hn t hh) rfl
      have hnode := ihn hd1 hn
      have htail : mapChildrenOfL t f ns = ns := mapChildrenOfL_id_of_absent t f ns htnot
      rw [htail]
      rw [← List.append_assoc]
      exact List.Perm.append_right _ hnode
    | inr hns =>
      -- target in the tail; absent from the head node
      have htnot : t ∉ n.uuids := fun hh => (hdisj t hh t hns) rfl
      have hnode : mapChildrenOf t f n = n := mapChildrenOf_id_of_absent t f n htnot
      rw [hnode]
      have htail := ins hd2 hns
      -- n.uuids ++ uuidsL(mcL ns) ~ xs ++ (n.uuids ++ uuidsL ns)
      exact List.Perm.trans (List.Perm.append_left n.uuids htail) (perm_ab_ba_c _ _ _)

/-! ## insert validity + the state machine -/

/-- a fresh singleton insertion preserves Nodup -/
theorem nodup_cons_fresh (x : String) (l : List String) (hn : l.Nodup) (hf : x ∉ l) :
    (x :: l).Nodup := by
  rw [List.nodup_cons]
  exact ⟨hf, hn⟩

theorem valid_insert (d : Doc) (parent : String) (after : Option String) (uuid content : String)
    (hv : d.valid) (hfresh : uuid ∉ d.uuids) :
    (d.insert parent after uuid content).valid := by
  unfold Doc.valid Doc.insert Doc.uuids at *
  split
  · -- parent = root: edit applies directly to the roots
    have perm := uuidsL_insertEdit after ⟨uuid, content, []⟩ d.roots
    have hxu : Node.uuids ⟨uuid, content, []⟩ = [uuid] := by
      rw [Node.uuids_eq]
      simp [Node.uuidsL]
    rw [hxu] at perm
    exact (List.Perm.nodup_iff perm).mpr (nodup_cons_fresh uuid _ hv hfresh)
  · -- parent is some node
    by_cases hpresent : parent ∈ Node.uuidsL d.roots
    · -- exactly one application: perm-cons with the fresh leaf
      have perm := mapChildrenOfL_perm_of_present parent [uuid] (insertEdit after ⟨uuid, content, []⟩)
        (fun l => by
          have h := uuidsL_insertEdit after ⟨uuid, content, []⟩ l
          have hxu : Node.uuids ⟨uuid, content, []⟩ = [uuid] := by
            rw [Node.uuids_eq]
            simp [Node.uuidsL]
          rw [hxu] at h
          exact h)
        d.roots hv hpresent
      exact (List.Perm.nodup_iff perm).mpr (nodup_cons_fresh uuid _ hv hfresh)
    · -- parent absent: document unchanged
      have hid : mapChildrenOfL parent (insertEdit after ⟨uuid, content, []⟩) d.roots = d.roots :=
        mapChildrenOfL_id_of_absent parent _ d.roots hpresent
      show (Node.uuidsL (mapChildrenOfL parent (insertEdit after ⟨uuid, content, []⟩) d.roots)).Nodup
      rw [hid]
      exact hv

/-- freshness side condition: insert events must supply uuids that are
    fresh in the current state. All other events are unconstrained. -/
def Op.freshIn (d : Doc) : Op → Prop
  | .insert _ _ uuid _ => uuid ∉ d.uuids
  | _ => True

/-- the key safety theorem: every single step preserves validity. -/
theorem valid_step (d : Doc) (op : Op) (hv : d.valid) (hf : op.freshIn d) :
    (d.step op).valid := by
  cases op with
  | insert parent after uuid content =>
    exact valid_insert d parent after uuid content hv hf
  | delete u => exact valid_delete d u hv
  | move u up => exact valid_move d u up hv
  | indent u => exact valid_indent d u hv
  | outdent u => exact valid_outdent d u hv
  | save u content => exact valid_save d u content hv

/-- freshness of a whole trace: each insert is fresh in the state it
    actually runs in. -/
def FreshTrace : Doc → List Op → Prop
  | _, [] => True
  | d, op :: ops => op.freshIn d ∧ FreshTrace (d.step op) ops

/-- THE state machine theorem: valid documents stay valid under every
    well-formed trace — no cycles, no orphans, no duplicated blocks,
    no dangling references, ever. -/
theorem valid_run (d : Doc) (ops : List Op) :
    d.valid → FreshTrace d ops → (d.run ops).valid := by
  induction ops generalizing d with
  | nil => intro hv _; exact hv
  | cons op ops ih =>
    intro hv hf
    unfold FreshTrace at hf
    have hstep : (d.step op).valid := valid_step d op hv hf.1
    exact ih (d.step op) hstep hf.2

end Outliner
