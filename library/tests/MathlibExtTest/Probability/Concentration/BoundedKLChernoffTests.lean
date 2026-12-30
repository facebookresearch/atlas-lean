/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.BoundedKLChernoff
import Mathlib.Tactic

/-!
# Tests for the relative-entropy Chernoff bound

* For $10$ independent variables with values in $[0, 1]$ and average mean $1/2$, the average is
  $1$ with probability at most $2^{-10}$, and $0$ with probability at most $2^{-10}$.

The examples assume $10$ independent measurable variables with values in $[0, 1]$ almost surely
and average mean $1/2$ on a probability space.
-/

namespace MathlibExtTest.Probability.Concentration.BoundedKLChernoff

open MeasureTheory ProbabilityTheory MathlibExt.InformationTheory
  MathlibExt.Probability.Concentration.BoundedKLChernoff
open scoped unitInterval

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

-- The parameter `1/2` as a point of the unit interval.
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

-- `1/2` is neither endpoint of the unit interval.
private lemma half_ne_zero : half ≠ 0 := fun h => by
  have := congrArg Subtype.val h
  norm_num [half] at this

private lemma half_ne_one : half ≠ 1 := fun h => by
  have := congrArg Subtype.val h
  norm_num [half] at this

-- The relative entropy `d(1 ‖ 1/2)` is `log 2`.
private lemma toReal_one_half : (binaryRelativeEntropy 1 half).toReal = Real.log 2 := by
  rw [binaryRelativeEntropy_eq_ofReal _ _ (fun h => absurd h half_ne_zero) (fun _ => rfl)]
  simp only [Set.Icc.coe_one, sub_self, zero_mul, add_zero, one_mul]
  rw [ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num [half]))]
  norm_num [half]

-- The relative entropy `d(0 ‖ 1/2)` is `log 2`.
private lemma toReal_zero_half : (binaryRelativeEntropy 0 half).toReal = Real.log 2 := by
  rw [binaryRelativeEntropy_eq_ofReal _ _ (fun _ => rfl) (fun h => absurd h half_ne_one)]
  simp only [Set.Icc.coe_zero, zero_mul, zero_add, sub_zero, one_mul]
  rw [ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num [half]))]
  norm_num [half]

-- `exp (-(10 log 2)) = 2⁻¹⁰`.
private lemma exp_ten_log_two : Real.exp (-((10 : ℕ) * Real.log 2)) = 1 / 2 ^ 10 := by
  rw [neg_mul_eq_mul_neg, Real.exp_nat_mul, ← Real.log_inv, Real.exp_log (by norm_num)]
  norm_num

/-- For $10$ independent variables with values in $[0, 1]$ and average mean $1/2$, the average is
$1$ with probability at most $2^{-10}$, and $0$ with probability at most $2^{-10}$. -/
example {X : Fin 10 → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : (∑ i, ∫ ω, X i ω ∂P) / 10 = 1 / 2) :
    P.real {ω | 1 ≤ (∑ i, X i ω) / 10} ≤ 1 / 2 ^ 10 ∧
      P.real {ω | (∑ i, X i ω) / 10 ≤ 0} ≤ 1 / 2 ^ 10 := by
  have hm : (∑ i, ∫ ω, X i ω ∂P) / (10 : ℕ) = (half : ℝ) := by
    simpa [half] using hmean
  have hp0 : 0 < (half : ℝ) := by norm_num [half]
  have hp1 : (half : ℝ) < 1 := by norm_num [half]
  constructor
  · have h := measureReal_avg_ge_le_exp (by norm_num) hX hind h01 hm hp0 hp1
      (q := 1) unitInterval.le_one'
    rw [toReal_one_half, exp_ten_log_two] at h
    simpa using h
  · have h := measureReal_avg_le_le_exp (by norm_num) hX hind h01 hm hp0 hp1
      (q := 0) unitInterval.nonneg'
    rw [toReal_zero_half, exp_ten_log_two] at h
    simpa using h

end MathlibExtTest.Probability.Concentration.BoundedKLChernoff
