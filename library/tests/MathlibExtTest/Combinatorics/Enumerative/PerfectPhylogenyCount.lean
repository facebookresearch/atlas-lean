/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PerfectPhylogenyCount

/-! # Tests for the counts of rooted binary perfect phylogenies -/

@[expose] public section

open MathlibExt.Biology.Phylogenetics.TreeCount MathlibExt.Combinatorics

namespace PerfectPhylogenyCountTest

open NonPlaneTree PerfectPhylogeny

/-! ### Non-plane trees -/

-- Exchanging the subtrees of the root changes nothing.
example : node (leaf 1) (node (leaf 2) (leaf 3)) = node (node (leaf 3) (leaf 2)) (leaf 1) := by
  rw [node_comm (leaf 2), node_comm]

-- Different leaf labels give different trees.
example : node (leaf 1) (leaf 2) ≠ node (leaf 1) (leaf 1) := by
  rw [Ne, node_eq_node_iff]
  simp [leaf_injective.eq_iff]

-- The leaf labels, with multiplicity, and the unlabeled shape.
example : (node (leaf 4) (node (leaf 4) (leaf 1))).leaves = {4, 4, 1} := by
  simp [Multiset.insert_eq_cons]

example : (node (leaf 4) (node (leaf 4) (leaf 1))).shape =
    Horton.fork Horton.leaf (Horton.fork Horton.leaf Horton.leaf) := by
  simp

-- The 3-leaf caterpillar is the cherry joined with a leaf.
example : Horton.caterpillar 3 = Horton.fork (Horton.fork Horton.leaf Horton.leaf) Horton.leaf :=
  rfl

/-! ### Fixed number of leaves -/

example : count 9 1 = 1 := count_one 9 (by norm_num)

example : count 9 2 = 4 := by
  rw [count_two]

-- Sample size 6 and three leaves: 6, the entry for `s = 6` and `n = 3` in Table 2 of the source
-- (arXiv:2410.14915v1), its table of the numbers of perfect phylogenies by sample size and leaves.
example : count 6 3 = 6 := by
  have h := count_three 6
  have h1 : ⌊(((6 : ℕ) : ℚ) - 1) / 2⌋ = 2 := by
    rw [Int.floor_eq_iff]
    norm_num
  have h2 : ⌈(((6 : ℕ) : ℚ) - 1) / 2⌉ = 3 := by
    rw [Int.ceil_eq_iff]
    norm_num
  rw [h1, h2] at h
  exact_mod_cast h

example : count 7 4 = 17 := by
  have h := count_four_of_odd 7 ⟨3, rfl⟩
  norm_num at h
  exact_mod_cast h

example : count 8 4 = 30 := by
  have h := count_four_of_even 8 ⟨4, rfl⟩
  norm_num at h
  exact_mod_cast h

-- The recurrence for sample size 5 and three leaves, evaluated with the closed forms for one and
-- two leaves.
example : (count 5 3 : ℚ) = 4 := by
  rw [count_eq_sum 5 3 (by norm_num) (by norm_num),
    show Finset.Icc 1 (3 - 1) = {1, 2} from rfl, Finset.sum_pair (by norm_num),
    show Finset.Icc 1 (5 - 3 + 1) = {1, 2, 3} from rfl,
    show Finset.Icc 2 (5 - 3 + 2) = {2, 3, 4} from rfl]
  simp [Finset.sum_insert, count_two, count_one, show ¬ Even (3 : ℕ) by decide]
  norm_num

-- The generating function for one leaf satisfies $B_1(z) (1 - z) = z$.
example : countSeries 1 * (1 - PowerSeries.X) = PowerSeries.X := by
  rw [countSeries_one, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

-- The coefficient of $z^5$ in $B_2$ is $b_{5,2} = 2$.
example : PowerSeries.coeff 5 (countSeries 2) = 2 := by
  simp [countSeries, count_two]

/-! ### Fixed shape and caterpillars -/

example : shapeCount 5 Horton.leaf = 1 :=
  shapeCount_of_leafCount_eq_one 5 Horton.leaf rfl (by norm_num)

-- The balanced shape with four leaves and sample size 6: the cherry pairs with sample sizes
-- (2, 4) give 2 and the pair with sample sizes (3, 3) gives 1.
example : shapeCount 6 (Horton.fork (Horton.fork Horton.leaf Horton.leaf)
    (Horton.fork Horton.leaf Horton.leaf)) = 3 := by
  have h := shapeCount_fork_self 6 (Horton.fork Horton.leaf Horton.leaf)
  have hc : ∀ s, shapeCount s (Horton.fork Horton.leaf Horton.leaf) = s / 2 :=
    caterpillarCount_two
  simp only [hc, Horton.leafCount_fork, Horton.leafCount_leaf] at h
  rw [show Finset.Icc (1 + 1) (6 - (1 + 1)) = {2, 3, 4} from rfl] at h
  norm_num [Finset.sum_insert, show Even (6 : ℕ) by decide] at h
  exact_mod_cast h

-- The 3-leaf caterpillar is the fork of two different shapes.
example : shapeCount 5 (Horton.fork (Horton.fork Horton.leaf Horton.leaf) Horton.leaf) = 4 := by
  rw [shapeCount_fork_of_ne 5 (Horton.leaf_ne_fork _ _).symm]
  simp only [Horton.leafCount_fork, Horton.leafCount_leaf]
  rw [show Finset.Icc (1 + 1) (5 - 1) = {2, 3, 4} from rfl]
  have hl : ∀ s, 1 ≤ s → shapeCount s Horton.leaf = 1 :=
    fun s hs => shapeCount_of_leafCount_eq_one s _ rfl hs
  have hc : ∀ s, shapeCount s (Horton.fork Horton.leaf Horton.leaf) = s / 2 :=
    caterpillarCount_two
  simp [Finset.sum_insert, hc, hl 1 le_rfl, hl 2 (by norm_num), hl 3 (by norm_num)]

example : caterpillarCount 8 3 = 12 := by
  rw [caterpillarCount_eq_sum 8 3 (by norm_num), show Finset.Icc (3 - 1) (8 - 1) = {2, 3, 4, 5, 6, 7}
    from rfl]
  simp [Finset.sum_insert, caterpillarCount_two]

-- The generating function of the 2-leaf caterpillars, cleared of its denominator.
example : caterpillarSeries 2 * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) =
    PowerSeries.X ^ 2 := by
  rw [caterpillarSeries_eq 2 le_rfl, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

end PerfectPhylogenyCountTest
