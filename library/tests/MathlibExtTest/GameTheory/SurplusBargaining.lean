/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SurplusBargaining
import Mathlib.Tactic

open MathlibExt.GameTheory SurplusBargaining ShapleyValue BondarevaShapleyWanted

namespace MathlibExtTest.GameTheory.SurplusBargaining

-- Seller value one, buyer value ten, outside utilities one and two. A price of five, not
-- the seller's utility of four, implements the Shapley point.
example : (5 : ℝ) ∈ Set.Icc 1 (1 + 9) ∧
    (![5 - 1, 1 + 9 - 5] : Fin 2 → ℝ) ∈ maximizing 1 1 9 ![1, 2] :=
  (price_iff 9 1 2 5 (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

-- Two resource units buy one unit of the first utility. The optimum has utilities (7/2,5)
-- and resource transfers (7,5). Compare it with three different sets of standalone worths.
example : let x : Fin 2 → ℝ := ![7 / 2, 5]
    let y : Fin 2 → ℝ := ![2 * x 0, x 1]
    x ∈ maximizing 2 1 12 ![1, 0] ∧
    y = shapleyFormula (pairGame ![3, 1] 12) ∧
    (y ≠ shapleyFormula (pairGame ![0, 0] 12) ∧ IsCoreAllocation (pairGame ![0, 0] 12) y) ∧
    ¬ IsCoreAllocation (pairGame ![0, 10] 12) y := by
  intro x y
  have hx := ((maximizing_iff 2 1 12 (by norm_num) (by norm_num) ![1, 0]).2 x).mpr (by norm_num [x])
  have test (w : Fin 2 → ℝ) := resource_comparison 2 1 12 (by norm_num) (by norm_num) ![1, 0] w x hx
  simp only [one_mul] at test
  refine ⟨hx, (test ![3, 1]).1.mpr (by norm_num), ?_, ?_⟩
  · exact ⟨mt (test ![0, 0]).1.mp (by norm_num), (test ![0, 0]).2.mpr (by norm_num)⟩
  · exact mt (test ![0, 10]).2.mp (by norm_num)

-- Zero net resources collapse the problem to disagreement. Negative net resources make the
-- individually rational feasible region empty, even if disposal of resources is permitted.
example : (![2, 1] : Fin 2 → ℝ) ∈ maximizing 3 2 8 ![2, 1] ∧
    ¬ (agreements 3 2 7 ![2, 1]).Nonempty := by
  refine ⟨((maximizing_iff 3 2 8 (by norm_num) (by norm_num) ![2, 1]).2 _).mpr (by norm_num), ?_⟩
  exact mt (maximizing_iff 3 2 7 (by norm_num) (by norm_num) ![2, 1]).1.mp (by norm_num)

#print axioms MathlibExt.GameTheory.SurplusBargaining.maximizing_iff
#print axioms MathlibExt.GameTheory.SurplusBargaining.resource_comparison
#print axioms MathlibExt.GameTheory.SurplusBargaining.unit_transfer
#print axioms MathlibExt.GameTheory.SurplusBargaining.price_iff

end MathlibExtTest.GameTheory.SurplusBargaining
