/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.CorrelatedUnaffectedTraitPower

/-! # Tests for power gain from a correlated unaffected trait

Instantiates `jointPower_tendsto_one` at `n₁ = n₂ = 2`, `δ₁ = σ₁ = σ₂ = c = 1` and
exercises every conjunct: the central case, the interior positivity and formulas at
`ρ = 0`, both noncentrality limits and both power limits. Further checks use a nonzero
correlation with unequal standard deviations (`σ₁ = 1`, `σ₂ = 2`): the correlation-driven
gain `λ₁/(1-ρ²)` at `ρ = 1/2` and `ρ = -1/2`, each proved both from the interior formula
and directly by unfolding `jointNoncentrality` and `covariance`, the independence of the
joint noncentrality from `σ₂`, and a larger sample (`n₁ = 3`, `n₂ = 4`).
-/

namespace DomainsTest.Biology.StatisticalGenetics.CorrelatedUnaffectedTraitPower

open MeasureTheory ProbabilityTheory Filter Set
open WantedExt.Biology.CorrelatedUnaffectedTraitPowerWanted
open scoped Topology

theorem central_case :
    (noncentralFMeasure (2 + 2 - 3) (Nat.sub_pos_of_lt (show 3 < 2 + 2 by norm_num)) 0 :
      Measure ℝ) = snedecorFMeasure 2 (2 + 2 - 3) :=
  (jointPower_tendsto_one 2 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1

theorem interior_pos_zero : 0 < jointNoncentrality 2 2 1 1 1 0 :=
  ((jointPower_tendsto_one 2 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.1 0 (by simp)).1

theorem interior_formula_zero : jointNoncentrality 2 2 1 1 1 0 = 1 := by
  have h := (jointPower_tendsto_one 2 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 0 (by simp)
  rw [h.2.1]
  norm_num

theorem interior_ratio_zero :
    jointNoncentrality 2 2 1 1 1 0
      = singleTraitNoncentrality 2 2 1 1 / (1 - (0 : ℝ) ^ 2) :=
  ((jointPower_tendsto_one 2 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.1 0 (by simp)).2.2

theorem tendsto_noncentrality_one :
    Tendsto (jointNoncentrality 2 2 1 1 1) (𝓝[Ioo (-1 : ℝ) 1] 1) atTop :=
  (jointPower_tendsto_one 2 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.1

theorem tendsto_noncentrality_neg_one :
    Tendsto (jointNoncentrality 2 2 1 1 1) (𝓝[Ioo (-1 : ℝ) 1] (-1)) atTop :=
  (jointPower_tendsto_one 2 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.1

theorem power_tendsto_one :
    Tendsto (fun ρ => jointPower (2 + 2 - 3)
      (Nat.sub_pos_of_lt (show 3 < 2 + 2 by norm_num))
      (jointNoncentrality 2 2 1 1 1 ρ) 1) (𝓝[Ioo (-1 : ℝ) 1] 1) (𝓝 1) :=
  (jointPower_tendsto_one 2 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.1

theorem power_tendsto_neg_one :
    Tendsto (fun ρ => jointPower (2 + 2 - 3)
      (Nat.sub_pos_of_lt (show 3 < 2 + 2 by norm_num))
      (jointNoncentrality 2 2 1 1 1 ρ) 1) (𝓝[Ioo (-1 : ℝ) 1] (-1)) (𝓝 1) :=
  (jointPower_tendsto_one 2 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2

theorem nonzero_correlation_via_formula :
    jointNoncentrality 2 2 1 1 2 (1/2) = 4/3 := by
  have h := (jointPower_tendsto_one 2 2 1 1 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 (1/2) (by norm_num [mem_Ioo])
  rw [h.2.2]
  norm_num [singleTraitNoncentrality]

theorem nonzero_correlation_direct :
    jointNoncentrality 2 2 1 1 2 (1/2) = 4/3 := by
  have hinv : (covariance 1 2 (1/2 : ℝ))⁻¹ = (3 : ℝ)⁻¹ • !![(4 : ℝ), -1; -1, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [WantedExt.Biology.CorrelatedUnaffectedTraitPowerWanted.covariance,
        Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [jointNoncentrality, hinv]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  norm_num

theorem neg_correlation_via_formula :
    jointNoncentrality 2 2 1 1 2 (-1/2) = 4/3 := by
  have h := (jointPower_tendsto_one 2 2 1 1 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 (-1/2)
    (by norm_num [mem_Ioo])
  rw [h.2.2]
  norm_num [singleTraitNoncentrality]

theorem neg_correlation_direct :
    jointNoncentrality 2 2 1 1 2 (-1/2) = 4/3 := by
  have hinv : (covariance 1 2 (-1/2 : ℝ))⁻¹ = (3 : ℝ)⁻¹ • !![(4 : ℝ), 1; 1, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [WantedExt.Biology.CorrelatedUnaffectedTraitPowerWanted.covariance,
        Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [jointNoncentrality, hinv]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  norm_num

theorem larger_sample_via_formula :
    jointNoncentrality 3 4 1 1 2 (1/2) = 16/7 := by
  have h := (jointPower_tendsto_one 3 4 1 1 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 (1/2) (by norm_num [mem_Ioo])
  rw [h.2.2]
  norm_num [singleTraitNoncentrality]

theorem larger_sample_direct :
    jointNoncentrality 3 4 1 1 2 (1/2) = 16/7 := by
  have hinv : (covariance 1 2 (1/2 : ℝ))⁻¹ = (3 : ℝ)⁻¹ • !![(4 : ℝ), -1; -1, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [WantedExt.Biology.CorrelatedUnaffectedTraitPowerWanted.covariance,
        Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [jointNoncentrality, hinv]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  norm_num

theorem independent_of_second_std :
    jointNoncentrality 2 2 1 1 1 (1/2) = jointNoncentrality 2 2 1 1 2 (1/2) := by
  have h1 := (jointPower_tendsto_one 2 2 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 (1/2) (by norm_num [mem_Ioo])
  have h2 := (jointPower_tendsto_one 2 2 1 1 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 (1/2) (by norm_num [mem_Ioo])
  rw [h1.2.2, h2.2.2]

end DomainsTest.Biology.StatisticalGenetics.CorrelatedUnaffectedTraitPower
