/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Tree.Basic

/-!
# Split histories and ordered Yule trees

The forward event labels on a leaf's lineage are ordered from the root towards the leaf.
-/

public section

namespace WantedExt.Biology.SpeciationCountsWanted

/-- A split history for `n` tips assigns to each forward event `e + 1`, for `e = 0, …, n - 2`
(`n - 1` events), one of the `e + 1` current leaves, as an index `0, …, e` in left-to-right order.
Uniform histories are independent uniform choices at every step of the embedded pure-birth Yule
chain. -/
abbrev SplitHistory (n : ℕ) := (e : Fin (n - 1)) → Fin (e.val + 1)

/-- Replace leaf `i`, in left-to-right order, by a split labeled with its forward event rank.
The tree construction supplies indices smaller than the current number of leaves. -/
def splitLeaf (k i : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .node k .nil .nil
  | .node a l r =>
      if i < l.numLeaves then .node a (splitLeaf k i l) r
      else .node a l (splitLeaf k (i - l.numLeaves) r)

/-- The ranked binary tree built from the split history `h`: start from a single leaf and, for
`e = 0, …, n - 2` in turn, replace the leaf with index `h e` (left to right, from 0) by an internal
node labelled `e + 1` with two leaves. -/
def yuleTree (n : ℕ) (h : SplitHistory n) : BinaryTree ℕ :=
  (List.finRange (n - 1)).foldl (fun t e => splitLeaf (e.val + 1) (h e).val t) .nil

/-- Internal-node event ranks on the lineage to the `i`-th leaf, in forward order.
Its length is the root-to-tip edge depth. -/
def lineage : BinaryTree ℕ → ℕ → List ℕ
  | .nil, _ => []
  | .node a l r, i =>
      a :: (if i < l.numLeaves then lineage l i else lineage r (i - l.numLeaves))

-- Constructor equations form the cross-module interface to the recursive definitions.
theorem splitLeaf_nil (k i : ℕ) : splitLeaf k i .nil = .node k .nil .nil := by rw [splitLeaf]

theorem splitLeaf_node (k i a : ℕ) (l r : BinaryTree ℕ) :
    splitLeaf k i (.node a l r) = if i < l.numLeaves then .node a (splitLeaf k i l) r
      else .node a l (splitLeaf k (i - l.numLeaves) r) := by rw [splitLeaf]

theorem yuleTree_eq (n : ℕ) (h : SplitHistory n) :
    yuleTree n h = (List.finRange (n - 1)).foldl
      (fun t e => splitLeaf (e.val + 1) (h e).val t) .nil := by rw [yuleTree]

theorem lineage_nil (i : ℕ) : lineage .nil i = [] := by rw [lineage]

theorem lineage_node (a : ℕ) (l r : BinaryTree ℕ) (i : ℕ) :
    lineage (.node a l r) i =
      a :: (if i < l.numLeaves then lineage l i else lineage r (i - l.numLeaves)) := by
  rw [lineage]

end WantedExt.Biology.SpeciationCountsWanted
