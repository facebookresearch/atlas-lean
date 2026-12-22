/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Trees.TreeClusterPartitioning

set_option autoImplicit false

/-!
# Checks for greedy min-cut partitioning

The caterpillar `(((0, 1), 2), 3)` with every branch of length `1` and the threshold `α = 3`:
- the leaves `0` and `3` are at distance `4`;
- with no edge cut, the whole tree is one cluster, of diameter `4`, which is not feasible;
- the max-diameter greedy cuts the edge above the left subtree, which gives the clusters
  `{0, 1, 2}` and `{3}`, so every feasible cut set has at least two clusters;
- the sum-length greedy cuts the edge above the cherry `(0, 1)`, which gives the clusters `{0, 1}`
  and `{2, 3}`, so every cut set whose clusters have total branch length at most `3` has at least
  two clusters;
- the leaves `2` and `3` span the edges above `2`, `3` and the left subtree, of total length `3`;
- after cutting the edge above the left subtree, the leaf `3` is still connected to the root and
  the leaf `2` is not.

On the cherry `(0, 1)` with both branches of length `1` and `α = 1`, the two sides tie, and the
greedy cuts the right edge.
-/

open Cslib.Bioinformatics.Phylogenetics Cslib.Algorithms.TreeClusterPartitioning

namespace CSLibExtTest.Algorithms.Trees.TreeClusterPartitioning

/-- The caterpillar `(((0, 1), 2), 3)` with every branch of length `1`. -/
noncomputable def caterpillar : BranchLengthTree ℕ :=
  .node 1 (.node 1 (.node 1 (.leaf 0) 1 (.leaf 1)) 1 (.leaf 2)) 1 (.leaf 3)

/-- The positions of the four leaves. -/
example : leafPositions caterpillar =
    {[false, false, false], [false, false, true], [false, true], [true]} := by
  decide

/-- The leaves `0` and `3` are at distance `4`. -/
example : pathLength caterpillar [false, false, false] [true] = 4 := by
  have h : pathEdges [false, false, false] [true] =
      {[false], [false, false], [false, false, false], [true]} := by decide
  unfold pathLength
  rw [h]
  norm_num [edgeWeight, caterpillar]

/-- With no cut, the whole tree is one cluster, of diameter `4 > 3`. -/
example : ¬ IsMaxDiameterFeasible caterpillar 3 ∅ := by
  intro h
  have hS : leafPositions caterpillar ∈ clusters caterpillar ∅ := by decide
  have := h _ hS [false, false, false] (by decide) [true] (by decide)
  have h4 : pathLength caterpillar [false, false, false] [true] = 4 := by
    have h : pathEdges [false, false, false] [true] =
        {[false], [false, false], [false, false, false], [true]} := by decide
    unfold pathLength
    rw [h]
    norm_num [edgeWeight, caterpillar]
  rw [h4] at this
  norm_num at this

/-- The max-diameter greedy cuts the edge above the left subtree. -/
example : (greedyCut 3 max caterpillar).1 = {[false]} := by
  norm_num [greedyCut, caterpillar]

/-- Its two clusters are `{0, 1, 2}` and `{3}`. -/
example : clusters caterpillar {[false]} =
    {{[false, false, false], [false, false, true], [false, true]}, {[true]}} := by
  decide

/-- So every cut set whose clusters have diameter at most `3` has at least two clusters. -/
example (C : Finset (List Bool)) (hC : IsMaxDiameterFeasible caterpillar 3 C) :
    2 ≤ (clusters caterpillar C).card := by
  have h := (maxDiameter_greedyCut_optimal caterpillar (by norm_num : (0 : ℝ) ≤ 3)).2.1 C hC
  have hG : (greedyCut 3 max caterpillar).1 = {[false]} := by
    norm_num [greedyCut, caterpillar]
  have h2 : (clusters caterpillar {[false]}).card = 2 := by decide
  rw [hG, h2] at h
  exact h

/-- The sum-length greedy cuts the edge above the cherry `(0, 1)`. -/
example : (greedyCut 3 (· + ·) caterpillar).1 = {[false, false]} := by
  norm_num [greedyCut, caterpillar]

/-- Its two clusters are `{0, 1}` and `{2, 3}`. -/
example : clusters caterpillar {[false, false]} =
    {{[false, false, false], [false, false, true]}, {[false, true], [true]}} := by
  decide

/-- So every cut set whose clusters have total branch length at most `3` has at least two
clusters. -/
example (C : Finset (List Bool)) (hC : IsSumLengthFeasible caterpillar 3 C) :
    2 ≤ (clusters caterpillar C).card := by
  have hw : ∀ s, 0 ≤ edgeWeight caterpillar s := by
    intro s
    rcases s with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, s⟩⟩⟩⟩ <;>
      norm_num [edgeWeight, caterpillar]
  have h := (sumLength_greedyCut_optimal caterpillar (by norm_num : (0 : ℝ) ≤ 3) hw).2 C hC
  have hG : (greedyCut 3 (· + ·) caterpillar).1 = {[false, false]} := by
    norm_num [greedyCut, caterpillar]
  have h2 : (clusters caterpillar {[false, false]}).card = 2 := by decide
  rw [hG, h2] at h
  exact h

/-- The leaves `2` and `3` span three edges of length `1`. -/
example : spanLength caterpillar {[false, true], [true]} = 3 := by
  have h : spanEdges {[false, true], [true]} = {[false], [false, true], [true]} := by decide
  unfold spanLength
  rw [h]
  norm_num [edgeWeight, caterpillar]

/-- After cutting the edge above the left subtree, the leaf `3` is connected to the root and the
leaf `2` is not. -/
example : RootConnected {[false]} [true] ∧ ¬ RootConnected {[false]} [false, true] := by
  decide

/-- The cherry `(0, 1)` with both branches of length `1`. -/
noncomputable def cherry : BranchLengthTree ℕ := .node 1 (.leaf 0) 1 (.leaf 1)

/-- With `α = 1` both sides of the root reach `1`, a tie, and the max-diameter greedy cuts the
right edge. -/
example : (greedyCut 1 max cherry).1 = {[true]} := by
  norm_num [greedyCut, cherry]

end CSLibExtTest.Algorithms.Trees.TreeClusterPartitioning
