/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.GameTree.RandomizedNandTree

/-!
# Tests for randomized NAND trees

* An exact example: on the worst false tree of height $2$, a node over two nodes that each have a
  false and a true leaf, the algorithm reads $24$ leaves in all over the $8$ choices of coins, so
  $3$ on average, between $\lambda^2 \approx 2.84$ and $2\lambda \approx 3.37$.
* A complete tree of height $3$ on which reading the left child first at every node reads all
  $8$ leaves.
* The general bounds applied to the worst false tree of height $2$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.GameTree.RandomizedNandTree

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.RandomizedNandTree NandTree
open scoped ENNReal

-- On the worst false tree of height 2 the algorithm reads 3 leaves on average.
example : expectedReads (worst false 2) = 3 := by
  have hs : ∑ c : Coins (worst false 2), (run (worst false 2) c).time = 24 := by decide
  have hc : Fintype.card (Coins (worst false 2)) = 8 := by decide
  rw [expectedReads, TimeM.expectedTime, PMF.expectENN_uniformOfFintype, hc, ← Nat.cast_sum, hs,
    ← ENNReal.div_eq_inv_mul, eq_comm, ENNReal.eq_div_iff (by norm_num) (by norm_num)]
  norm_num

-- A complete tree of height 3 whose true nodes have a true left child and a false right child.
private def allRead : NandTree :=
  .node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf true) (.leaf true)))
    (.node (.node (.leaf true) (.leaf false)) (.node (.leaf true) (.leaf true)))

-- The coins that read the left child first at every node.
private def leftFirst : (t : NandTree) → Coins t
  | .leaf _ => ()
  | .node l r => (true, leftFirst l, leftFirst r)

-- Reading the left child first, the algorithm reads all 8 leaves of this tree.
example : value allRead = false ∧ height allRead = 3 ∧ leaves allRead = 8 ∧
    (run allRead (leftFirst allRead)).time = 8 := by
  decide

-- The general bounds on the worst false tree of height 2.
example : ENNReal.ofReal (((1 + √33) / 4) ^ 2) ≤ expectedReads (worst false 2) ∧
    expectedReads (worst false 2) ≤ ENNReal.ofReal (2 * ((1 + √33) / 4) ^ (2 - 1)) :=
  ⟨le_expectedReads_worst_false 2,
    expectedReads_le_of_value_false (value_worst false 2) (height_worst false 2).le one_le_two⟩

end CSLibExtTest.Algorithms.Lean.GameTree.RandomizedNandTree
