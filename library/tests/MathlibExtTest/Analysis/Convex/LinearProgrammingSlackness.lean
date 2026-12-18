/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Analysis.Convex.LinearProgrammingSlackness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Complementary slackness tests

A strictly unused second resource has zero price at an optimal allocation. When its price
is raised, feasibility survives but equality does not. Without primal feasibility the slack
products can cancel, so equality of the objectives alone need not imply complementarity.
-/

public section

namespace MathlibExtTest.Analysis.Convex.LinearProgrammingSlackness

open MathlibExt.Analysis.Convex.LPDuality
open scoped Matrix

/-- Row constraints `s+t ≤ 2` and `t ≤ 4` of the test program. -/
@[expose] def A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]

/-- One active variable and one unused resource; both sorts of slack products vanish. -/
theorem complementaryExample :
    (∀ i, (![3, 0] : Fin 2 → ℝ) i *
      ((![(2 : ℝ), 4] : Fin 2 → ℝ) i - (A *ᵥ ![2, 0]) i) = 0) ∧
    (∀ j, (![2, 0] : Fin 2 → ℝ) j *
      ((Aᵀ *ᵥ ![3, 0]) j - (![3, 1] : Fin 2 → ℝ) j) = 0) := by
  apply (objectives_eq_iff_complementarySlackness A ![2, 4] ![3, 1]
    (x := ![2, 0]) (y := ![3, 0]) ?_ ?_ ?_ ?_).mp
  · norm_num [dotProduct, Fin.sum_univ_two]
  · exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  · intro i
    fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  · intro j
    change _ ≤ ∑ k, A k j * (![3, 0] : Fin 2 → ℝ) k
    fin_cases j <;> norm_num [A, Fin.sum_univ_two]

/-- Conversely the complementary allocation and prices have equal objectives. -/
theorem exampleObjectivesAgree :
    (![3, 1] : Fin 2 → ℝ) ⬝ᵥ ![2, 0] = (![2, 4] : Fin 2 → ℝ) ⬝ᵥ ![3, 0] := by
  apply (objectives_eq_iff_complementarySlackness A ![2, 4] ![3, 1]
    (x := ![2, 0]) (y := ![3, 0]) ?_ ?_ ?_ ?_).mpr complementaryExample
  · exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  · intro i
    fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  · intro j
    change _ ≤ ∑ k, A k j * (![3, 0] : Fin 2 → ℝ) k
    fin_cases j <;> norm_num [A, Fin.sum_univ_two]

/-- Raising the unused resource's price preserves dual feasibility but opens a gap of four. -/
theorem unusedResourcePriceGap :
    (0 ≤ (![3, 1] : Fin 2 → ℝ) ∧ (![3, 1] : Fin 2 → ℝ) ≤ Aᵀ *ᵥ ![3, 1]) ∧
      (![2, 4] : Fin 2 → ℝ) ⬝ᵥ ![3, 1] - (![3, 1] : Fin 2 → ℝ) ⬝ᵥ ![2, 0] = 4 := by
  refine ⟨⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · intro j
    change _ ≤ ∑ k, A k j * (![3, 1] : Fin 2 → ℝ) k
    fin_cases j <;> norm_num [A, Fin.sum_univ_two]
  · rw [dualityGap_eq_slackProducts A]
    have hAt : Aᵀ *ᵥ (![3, 1] : Fin 2 → ℝ) = ![3, 4] := by
      ext j
      change (∑ k, A k j * (![3, 1] : Fin 2 → ℝ) k) = _
      fin_cases j <;> norm_num [A, Fin.sum_univ_two]
    rw [hAt]
    norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Matching objectives without primal feasibility: the first resource is overused and
its positive price times its slack is not zero. -/
theorem equalityWithoutFeasibility :
    (![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, 1] = (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![2, 0] ∧
      ¬ (A *ᵥ ![2, 0] ≤ (![1, 1] : Fin 2 → ℝ)) ∧
      (1 : ℝ) * (1 - (A *ᵥ ![2, 0]) 0) ≠ 0 := by
  refine ⟨?_, fun h => ?_, ?_⟩
  · norm_num [dotProduct, Fin.sum_univ_two]
  · have := h 0
    norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
  · norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end MathlibExtTest.Analysis.Convex.LinearProgrammingSlackness
