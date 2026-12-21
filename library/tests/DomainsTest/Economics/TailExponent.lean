/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.TailExponent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests for `Domains.Economics.TailExponent`

On the two-point instance with values `(1/2, 2)` and weights `(9/10, 1/10)`, the mean is
`13/20 < 1` while the value `2` carries positive weight, so
`MathlibExt.Economics.TailExponentWanted.tailExponent_unique_positive_root` gives a unique
positive root, and every positive root exceeds `1`.
-/

open MathlibExt.Economics.TailExponentWanted

namespace DomainsTest.Economics.TailExponent

/-- Test values `(1/2, 2)` on `Fin 2`. -/
private noncomputable def a : Fin 2 → ℝ := fun i => if i = 0 then 1 / 2 else 2

/-- Test weights `(9/10, 1/10)` on `Fin 2`. -/
private noncomputable def w : Fin 2 → ℝ := fun i => if i = 0 then 9 / 10 else 1 / 10

/-- `a 0 = 1 / 2`. -/
private theorem a_zero : a 0 = 1 / 2 := by simp [a]

/-- `a 1 = 2`. -/
private theorem a_one : a 1 = 2 := by simp [a]

/-- `w 0 = 9 / 10`. -/
private theorem w_zero : w 0 = 9 / 10 := by simp [w]

/-- `w 1 = 1 / 10`. -/
private theorem w_one : w 1 = 1 / 10 := by simp [w]

/-- The test values are positive. -/
private theorem test_hpos : ∀ i, 0 < a i := by
  rw [Fin.forall_fin_two, a_zero, a_one]
  constructor <;> norm_num

/-- The test weights are nonnegative. -/
private theorem test_hw_nonneg : ∀ i, 0 ≤ w i := by
  rw [Fin.forall_fin_two, w_zero, w_one]
  constructor <;> norm_num

/-- The test weights sum to one. -/
private theorem test_hw_sum : ∑ i, w i = 1 := by
  rw [Fin.sum_univ_two, w_zero, w_one]
  norm_num

/-- The test mean is `13/20 < 1`. -/
private theorem test_hexp : ∑ i, w i * a i < 1 := by
  rw [Fin.sum_univ_two, w_zero, w_one, a_zero, a_one]
  norm_num

/-- The test instance puts positive mass above `1`. -/
private theorem test_hgt : ∃ i, 0 < w i ∧ 1 < a i :=
  ⟨1, by rw [w_one]; norm_num, by rw [a_one]; norm_num⟩

/-- `φ(0) = 1` on the test instance. -/
private theorem test_momentFn_zero : momentFn 2 a w 0 = 1 := by
  simp only [momentFn, Fin.sum_univ_two, Real.rpow_eq_pow, Real.rpow_zero, mul_one,
    w_zero, w_one]
  norm_num

/-- `φ(1)` is the mean `13/20` on the test instance. -/
private theorem test_momentFn_one : momentFn 2 a w 1 = 13 / 20 := by
  simp only [momentFn, Fin.sum_univ_two, Real.rpow_eq_pow, Real.rpow_one, w_zero, w_one,
    a_zero, a_one]
  norm_num

/-- The tail exponent exists above one on the test instance, combining existence with the
`1 < μ` bound of
`MathlibExt.Economics.TailExponentWanted.tailExponent_unique_positive_root`. -/
example : ∃ μ, 1 < μ ∧ momentFn 2 a w μ = 1 := by
  obtain ⟨hex, habove⟩ := tailExponent_unique_positive_root a w test_hpos test_hw_nonneg
    test_hw_sum test_hexp test_hgt
  obtain ⟨μ, hμ⟩ := hex.exists
  exact ⟨μ, habove μ hμ.1 hμ.2, hμ.2⟩

/-- The positive root is unique on the test instance. -/
example : ∀ μ₁ μ₂ : ℝ, 0 < μ₁ → momentFn 2 a w μ₁ = 1 → 0 < μ₂ →
    momentFn 2 a w μ₂ = 1 → μ₁ = μ₂ := by
  intro μ₁ μ₂ h1 he1 h2 he2
  obtain ⟨hex, -⟩ := tailExponent_unique_positive_root a w test_hpos test_hw_nonneg
    test_hw_sum test_hexp test_hgt
  exact hex.unique ⟨h1, he1⟩ ⟨h2, he2⟩

end DomainsTest.Economics.TailExponent
