/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.ExplorationTree

/-!
# Exploration tree tests

Exploration trees with branching factor `K = 2`, that of the dyadic partition of `[0, 1)`:
expanding the root, then the leaf `(1, 1)`. The tree has `2` expanded nodes, the root and `(1, 1)`,
the node `(1, 0)` is a leaf, the node `(2, 2)` is a leaf of largest depth, and the depth is `2`;
the tree is an exploration tree, finite, with a leaf.
For a hierarchical partition, the count of expanded nodes holds with `branching_pos`. For `K = 0`,
expanding the root adds nothing, and the count fails: the tree obtained by one expansion has no
expanded node.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization

open Set Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.Node

/-! ## Branching factor `2`: expanding the root, then the leaf `(1, 1)` -/

/-- The tree `{(0, 0), (1, 0), (1, 1)}` obtained by expanding the root. -/
def T₁ : Set (Node 2) := expand {root} root

/-- The tree obtained from `T₁` by expanding its leaf `(1, 1)`. -/
def T₂ : Set (Node 2) := expand T₁ (root.child 1)

theorem isExplorationTree_T₁ : IsExplorationTreeAfter 1 T₁ :=
  .expand .root isLeaf_singleton_root

/-- The child `(1, 1)` of the root is the node `⟨1, 1⟩`. -/
example : (root.child 1 : Node 2) = ⟨1, 1⟩ := rfl

theorem isLeaf_T₁ (k : Fin 2) : IsLeaf T₁ (root.child k) := by
  refine ⟨child_mem_expand _ _ k, fun j hj ↦ ?_⟩
  rcases mem_expand.1 hj with hj | ⟨i, hi⟩
  · exact child_ne_root _ _ (mem_singleton_iff.1 hj)
  · exact child_ne_root _ _ (child_inj.1 hi).1.symm

theorem isExplorationTree_T₂ : IsExplorationTreeAfter 2 T₂ :=
  .expand isExplorationTree_T₁ (isLeaf_T₁ 1)

/-- The root and `(1, 1)` are the expanded nodes of `T₂`. -/
example : expandedNodes T₂ = {root.child 1, root} := by
  rw [T₂, isExplorationTree_T₁.expandedNodes_expand one_le_two (isLeaf_T₁ 1), T₁,
    IsExplorationTreeAfter.root.expandedNodes_expand one_le_two isLeaf_singleton_root,
    expandedNodes_singleton_root, insert_empty_eq]

/-- `T₂` has `2` expanded nodes, as it is obtained by `2` expansions. -/
example : (expandedNodes T₂).ncard = 2 := isExplorationTree_T₂.ncard_expandedNodes one_le_two

/-- The node `(1, 0)` is still a leaf of `T₂`. -/
example : IsLeaf T₂ (root.child 0) := by
  refine ⟨Set.subset_union_left (isLeaf_T₁ 0).1, fun j hj ↦ ?_⟩
  rcases mem_expand.1 hj with hj | ⟨i, hi⟩
  · exact (isLeaf_T₁ 0).2 j hj
  · exact absurd (child_inj.1 (child_inj.1 hi).1).2 (by decide)

/-- The depth of `T₂` is `2`. -/
theorem depth_T₂ : depth T₂ = 2 := by
  refine le_antisymm (csSup_le (isExplorationTree_T₂.nonempty.image _) ?_) ?_
  · rintro _ ⟨n, hn, rfl⟩
    rcases mem_expand.1 hn with hn | ⟨k, rfl⟩
    · rcases mem_expand.1 hn with hn | ⟨k, rfl⟩
      · rw [mem_singleton_iff.1 hn]
        exact Nat.zero_le _
      · exact Nat.le_succ _
    · exact le_rfl
  · exact le_depth isExplorationTree_T₂.finite (child_mem_expand _ _ 0)

/-- The node `(2, 2)`, of largest depth, is a leaf of `T₂`. -/
example : IsLeaf T₂ ((root.child 1).child 0) :=
  isLeaf_of_fst_eq_depth isExplorationTree_T₂.finite (child_mem_expand _ _ 0) depth_T₂.symm

/-- `T₂` is an exploration tree, so it is finite and has a leaf. -/
example : IsExplorationTree T₂ ∧ T₂.Finite ∧ ∃ n, IsLeaf T₂ n :=
  ⟨⟨2, isExplorationTree_T₂⟩, IsExplorationTree.finite ⟨2, isExplorationTree_T₂⟩,
    IsExplorationTree.exists_isLeaf ⟨2, isExplorationTree_T₂⟩⟩

/-! ## A hierarchical partition -/

/-- For a hierarchical partition with branching factor `K`, `0 < K`, so an exploration tree
obtained by `t` expansions has `t` expanded nodes. -/
example {X : Type*} {K t : ℕ} (P : HierarchicalPartition X K) {T : Set (Node K)}
    (hT : IsExplorationTreeAfter t T) : (expandedNodes T).ncard = t :=
  hT.ncard_expandedNodes P.branching_pos

/-! ## Branching factor `0` -/

/-- For `K = 0`, expanding the root adds nothing. -/
theorem expand_root_zero : expand ({root} : Set (Node 0)) root = {root} :=
  union_eq_left.2 (range_subset_iff.2 fun k ↦ k.elim0)

/-- For `K = 0`, the tree obtained by one expansion has no expanded node, so the count of expanded
nodes needs `0 < K`. -/
example : IsExplorationTreeAfter 1 ({root} : Set (Node 0)) ∧
    (expandedNodes ({root} : Set (Node 0))).ncard = 0 :=
  ⟨expand_root_zero ▸ .expand .root isLeaf_singleton_root, by simp⟩

end CSLibExtTest.MachineLearning.OptimisticOptimization
