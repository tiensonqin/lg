-- Outliner.lean — hand-written Lean 4 target model for the lg outliner core.
-- Purpose: pin down the verification-friendly shape BEFORE writing the
-- lg->Lean emitter. Lessons here decide what lg coding style core
-- libraries must use to stay verifiable.
--
-- Key modeling decision: inductive rose tree, not flat key->attr maps.
-- The flat map representation needs reachability (transitive closure) and
-- finite-map extensionality for its invariants -- both are automation
-- poison. Structural recursion over an inductive tree gives decidable
-- computation AND straightforward induction proofs.

namespace Outliner

inductive Node where
  | mk (uuid content : String) (children : List Node)
  deriving Repr

structure Doc where
  roots : List Node
  deriving Repr

-- Every uuid in a node tree, depth-first (mirrors lg subtree-uuids).
def Node.uuids : Node → List String
  | ⟨u, _, cs⟩ => u :: (cs.map uuids).flatten

def Doc.uuids (d : Doc) : List String :=
  (d.roots.map Node.uuids).flatten

-- The safety invariant in executable form:
-- no uuid appears twice anywhere in the document.
def Doc.validUuids (d : Doc) : Prop :=
  d.uuids.Nodup

-- lookup: content of the node with this uuid, if present.
-- Nested recursion over a rose tree needs the node/list pair unfolded
-- as explicit mutual structural recursion.
mutual
def Node.lookup (u : String) : Node → Option String
  | ⟨u', c, cs⟩ =>
    if u' = u then some c
    else lookupList u cs

def lookupList (u : String) : List Node → Option String
  | [] => none
  | n :: ns => (Node.lookup u n) <|> lookupList u ns
end

def Doc.lookup (u : String) (d : Doc) : Option String :=
  lookupList u d.roots

-- TODO next: insert/delete/indent/outdent as recursive tree transforms,
-- then theorem: each preserves validUuids.
-- Proof sketches: insert places a FRESH uuid (hypothesis) so nodup is
-- preserved; delete/filter only removes; indent/outdent rearrange
-- existing subtrees -- the uuid multiset is invariant under rearrangement,
-- which is the crux lemma (List.flatten permutation reasoning).

end Outliner
