/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.ProofNumbers

/-!
# Tests for proof numbers

* One leaf: both numbers are `1`.
* A position of the first player with three leaves: `pn = 1`, `dn = 3`.
* Depth two with two children everywhere: `pn = dn = 2`, and `pn` also from the complete-tree
  theorem.
* An unbalanced tree: the least proving set is one leaf, the least disproving sets have two leaves,
  and the descent ends at the leaf that lies in both.
-/

open Finset
open Cslib.Algorithms.Lean.AlphaBeta
open Cslib.Algorithms.Lean.ProofNumbers

namespace CSLibExtTest.Algorithms.Lean.GameTree.ProofNumbers

/-! ### One leaf -/

-- A leaf has proof and disproof numbers `1`, for either player to move.
example (p : Bool) (i : ℕ) :
    proofNumber p (.leaf i : GameTree ℕ) = 1 ∧ disproofNumber p (.leaf i : GameTree ℕ) = 1 := by
  simp [disproofNumber, proofNumber]

/-! ### Three leaves under the first player -/

-- One won leaf proves the win; all three must be lost to prove the loss.
example :
    proofNumber true (.node [.leaf 0, .leaf 1, .leaf 2] : GameTree ℕ) = 1 ∧
      disproofNumber true (.node [.leaf 0, .leaf 1, .leaf 2] : GameTree ℕ) = 3 := by
  simp [disproofNumber, proofNumber, proofNumberList]
  norm_num

/-! ### Depth two with two children everywhere -/

-- The first player moves at the root, the second player at the two children.
example :
    proofNumber true (.node [.node [.leaf 0, .leaf 1], .node [.leaf 2, .leaf 3]] : GameTree ℕ) = 2 ∧
      disproofNumber true
        (.node [.node [.leaf 0, .leaf 1], .node [.leaf 2, .leaf 3]] : GameTree ℕ) = 2 := by
  simp [disproofNumber, proofNumber, proofNumberList]
  norm_num

-- The same proof number from the theorem on complete trees.
example :
    proofNumber true (.node [.node [.leaf 0, .leaf 1], .node [.leaf 2, .leaf 3]] : GameTree ℕ) =
      cutLeaves 2 2 := by
  have hu : Uniform 2 2
      (.node [.node [.leaf 0, .leaf 1], .node [.leaf 2, .leaf 3]] : GameTree ℕ) := by
    refine .node (by simp) fun t ht ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      exact .node (by simp) fun u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> exact .leaf _
  exact (proofNumber_uniform two_pos hu).1

/-! ### An unbalanced tree -/

-- The first player moves at the root, whose children are a position of the second player with the
-- leaves `1` and `2`, and the leaf `0`.
private def tree : GameTree ℕ := .node [.node [.leaf 1, .leaf 2], .leaf 0]

private theorem tree_nodup : (leafValues tree).Nodup := by
  simp [tree, leafValues, leafValuesList]

-- The numbers are `pn = 1` and `dn = 2`.
example : proofNumber true tree = 1 ∧ disproofNumber true tree = 2 := by
  simp [tree, disproofNumber, proofNumber, proofNumberList]
  norm_num

-- The leaf `0` proves the win, and the leaves `0` and `1` prove the loss.
example : ProvesWin true tree {0} ∧ ProvesLoss true tree {0, 1} := by
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · have h0 := hf 0 (by simp)
    simp [tree, minimax, minimaxList, h0]
  · have h0 := hf 0 (by simp)
    have h1 := hf 1 (by simp)
    simp [tree, minimax, minimaxList, h0, h1]

-- No set of fewer than two leaves proves the loss.
example (S : Finset ℕ) (hS : ProvesLoss true tree S) : 2 ≤ S.card := by
  have h := (proofNumber_eq_least true tree_nodup).2.2.1 S hS
  have hd : disproofNumber true tree = 2 := by
    simp [tree, disproofNumber, proofNumber, proofNumberList]
    norm_num
  rw [hd] at h
  exact_mod_cast h

-- The descent goes to the second child and ends at the leaf `0`.
example : IsMostProving true tree 0 := by
  refine .first (c := .leaf 0) (by simp) ?_ (.leaf false 0)
  simp [proofNumber, proofNumberList]

-- The leaf `0` lies in a least proving set and in a least disproving set.
example :
    (∃ S, ProvesWin true tree S ∧ 0 ∈ S ∧ (S.card : ℕ∞) = proofNumber true tree) ∧
      ∃ D, ProvesLoss true tree D ∧ 0 ∈ D ∧ (D.card : ℕ∞) = disproofNumber true tree := by
  have hp : proofNumber true tree = 1 := by
    simp [tree, proofNumber, proofNumberList]
  have hd : disproofNumber true tree = 2 := by
    simp [tree, disproofNumber, proofNumber, proofNumberList]
    norm_num
  have h := (isMostProving_mem_least (p := true) tree_nodup (by simp [hp])
    (by simp [hd])).2 0 (by
      refine .first (c := .leaf 0) (by simp) ?_ (.leaf false 0)
      simp [proofNumber, proofNumberList])
  exact ⟨h.1, h.2.1⟩

end CSLibExtTest.Algorithms.Lean.GameTree.ProofNumbers
