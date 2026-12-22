/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.Stairs2Index
import Mathlib.Tactic.NormNum

/-! # Tests for the stairs2 index

* The one-leaf tree has index $0$ and the cherry index $1$.
* Both drawings of the three-leaf tree have index $\tfrac34$, as computed by the root recursion and
  as given by the three-leaf theorem.
* On four leaves, the caterpillar has index $\frac13 (\frac13 + \frac12 + 1) = \frac{11}{18}$, and
  the fully balanced tree has index $1$; the index-one characterization separates them.
* The five-leaf tree joining the fully balanced four-leaf tree and a leaf has index
  $\frac14 (\frac14 + 3) = \frac{13}{16}$.
-/

namespace DomainsTest.Biology.Phylogenetics.Stairs2Index

open Domains.Biology.Phylogenetics.Stairs2Index
open MathlibExt.Biology.Phylogenetics.TreeCount PlaneTree

private def cherry : PlaneTree ℕ := node (leaf 0) (leaf 1)

private def caterpillar : PlaneTree ℕ := node (leaf 0) (node (leaf 1) (node (leaf 2) (leaf 3)))

private def balanced : PlaneTree ℕ := node (node (leaf 0) (leaf 1)) (node (leaf 2) (leaf 3))

private def echelon5 : PlaneTree ℕ := node balanced (leaf 4)

-- A single leaf has no internal vertex; its index is `0` by definition.
example : stairs2Index (leaf (7 : ℕ)) = 0 := stairs2Index_leaf 7

example : stairs2Index cherry = 1 := by
  norm_num [cherry, stairs2Index_node, PlaneTree.leaves]

-- The two drawings of the three-leaf tree, by the root recursion and by the three-leaf theorem.
example : stairs2Index (node (leaf 0) cherry) = 3 / 4 := by
  norm_num [cherry, stairs2Index_node, PlaneTree.leaves]

example : stairs2Index (node cherry (leaf 2)) = 3 / 4 :=
  stairs2Index_of_card_leaves_eq_three _ (by decide)

-- Exchanging the children of the root gives the other drawing, with the same index.
example : stairs2Index (node cherry (leaf 2)) = stairs2Index (node (leaf 2) cherry) :=
  stairs2Index_swap (.root _ _)

-- The root recursion with the larger subtree first, on the four-leaf caterpillar.
example : stairs2Index caterpillar =
    ((3 - 1) * stairs2Index (node (leaf 1) (node (leaf 2) (leaf 3))) + (1 - 1) * stairs2Index
      (leaf 0) + 1 / 3) / (3 + 1 - 1) := by
  rw [caterpillar, ← stairs2Index_swap (.root _ _), stairs2Index_node_of_le _ _ (by decide)]
  norm_num [PlaneTree.leaves]

example : stairs2Index caterpillar = 11 / 18 := by
  norm_num [caterpillar, stairs2Index_node, PlaneTree.leaves]

example : stairs2Index balanced = 1 := by
  norm_num [balanced, stairs2Index_node, PlaneTree.leaves]

-- The fully balanced tree has all leaves at depth two; the caterpillar has not.
example : balanced.AllLeavesAtDepth 2 :=
  (stairs2Index_eq_one_iff_allLeavesAtDepth balanced (by decide) (by decide)).1
    (by norm_num [balanced, stairs2Index_node, PlaneTree.leaves])

example : ¬ caterpillar.AllLeavesAtDepth 2 := by
  rw [← stairs2Index_eq_one_iff_allLeavesAtDepth caterpillar (by decide) (by decide)]
  norm_num [caterpillar, stairs2Index_node, PlaneTree.leaves]

-- Index one needs at least two leaves: the one-leaf tree is fully balanced of height zero.
example : ¬ ∃ k, 0 < k ∧ (leaf (0 : ℕ)).AllLeavesAtDepth k := by
  rw [← stairs2Index_eq_one_iff]
  simp

example : stairs2Index echelon5 = 13 / 16 := by
  norm_num [echelon5, balanced, stairs2Index_node, PlaneTree.leaves]

-- The bounds on a concrete tree, and the recursion with an empty second subtree.
example : stairs2Index echelon5 ∈ Set.Ioc 0 1 := stairs2Index_mem_Ioc echelon5 (by decide)

example : stairs2Index echelon5 =
    (((echelon5.leaves.card : ℝ) - 1) * stairs2Index echelon5 + ((0 : ℝ) - 1) * 0 +
      0 / (echelon5.leaves.card : ℝ)) / ((echelon5.leaves.card : ℝ) + 0 - 1) :=
  stairs2Index_eq_recursion_empty_right echelon5 (by decide)

-- The index is the mean of the ratios over the internal vertices.
example : stairs2Index cherry = (∑ p ∈ cherry.internalNodes,
    ((cherry.subtreeAt p).map rootRatio).getD 0) / cherry.internalNodes.card :=
  stairs2Index_eq_sum_div_card cherry (by decide)

-- Leaf labels play no role.
example : stairs2Index (caterpillar.relabel fun _ => ()) = 11 / 18 := by
  rw [stairs2Index_relabel]
  norm_num [caterpillar, stairs2Index_node, PlaneTree.leaves]

end DomainsTest.Biology.Phylogenetics.Stairs2Index
