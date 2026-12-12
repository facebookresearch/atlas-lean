/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.NumberTheory.SquareTriangularRepresentationRecurrences
import MathlibExt.NumberTheory.SquareRepresentationCongruences
import MathlibExt.NumberTheory.TriangularRepresentationWindow

/-! # The first two nonconstant coefficients of the theta powers

At total weight two, only two distinct coordinates of weight one contribute. Square
coordinates each admit two signs, whereas triangular coordinates are unsigned.
-/

namespace MetaMathlibExt.SquareTriangularTest

open Finset
open scoped ArithmeticFunction.sigma

private noncomputable abbrev r (m n : ℕ) : ℤ :=
  (Set.ncard {x : Fin m → ℤ | ∑ i, x i ^ 2 = (n : ℤ)} : ℕ)
private noncomputable abbrev t (m n : ℕ) : ℤ :=
  (Set.ncard {x : Fin m → ℕ | ∑ i, x i * (x i + 1) / 2 = n} : ℕ)

private lemma constant_terms (m : ℕ) : r m 0 = 1 ∧ t m 0 = 1 := by
  have hs : {x : Fin m → ℤ | ∑ i, x i ^ 2 = (0 : ℤ)} = {0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h; ext i
      have := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j))).mp h i (mem_univ i)
      change x i = 0; nlinarith only [this]
    · rintro rfl; simp
  have ht : {x : Fin m → ℕ | ∑ i, x i * (x i + 1) / 2 = 0} = {0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h; ext i
      have hz := (sum_eq_zero_iff.mp h) i (mem_univ i)
      have := Nat.le_mul_self (x i)
      have : 2 * x i ≤ x i * (x i + 1) := by nlinarith only [this]
      change x i = 0; omega
    · rintro rfl; simp
  simp only [r, t, Nat.cast_zero, hs, ht, Set.ncard_singleton, Nat.cast_one, and_self]

example (m : ℕ) (hm : 0 < m) : r m 2 = 2 * (m : ℤ) * (m - 1 : ℤ) ∧
    2 * t m 2 = (m : ℤ) * (m - 1 : ℤ) := by
  have h₁ := sum_squares_triangular_power_recurrences m hm 1
  have h₂ := sum_squares_triangular_power_recurrences m hm 2
  change (_ * r m 1 = _ ∧ _ * t m 1 = _) at h₁
  change (_ * r m 2 = _ ∧ _ * t m 2 = _) at h₂
  have hσ₁ : (σ 1) 1 = 1 := by decide
  have hσ₂ : (σ 1) 2 = 3 := by decide
  have hI : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp only [Icc_self, hI, sum_singleton, sum_pair (by decide : (1 : ℕ) ≠ 2), hσ₁, hσ₂] at h₁ h₂
  have rr := (constant_terms m).1; have tt := (constant_terms m).2
  norm_num only [show 1 - 1 = 0 by decide, show 2 - 2 = 0 by decide, show 2 - 1 = 1 by decide,
    ite_false, ite_true, sub_zero, mul_one, one_mul, hσ₁, hσ₂] at h₁ h₂
  change r m 1 = _ * (2 * r m 0) ∧ t m 1 = _ * t m 0 at h₁
  change 2 * r m 2 = _ * (2 * r m 1 + _ * r m 0) ∧
    2 * t m 2 = _ * (t m 1 + _ * t m 0) at h₂
  rw [rr, tt] at h₁ h₂
  rw [h₁.1, h₁.2] at h₂
  constructor <;> nlinarith [h₂.1, h₂.2]

-- Independent of the divisor recurrences: compute the product coefficient from the
-- one-coordinate theta coefficients. Three is triangular, but is not an integer square.
example : r 2 3 = 0 ∧ t 2 3 = 2 := by
  have hr : PowerSeries.coeff 3 (squareThetaSeries ^ 2) = r 2 3 := square_power 2 3
  have ht : PowerSeries.coeff 3 (triangularThetaSeries ^ 2) = t 2 3 := triangular_power 2 3
  rw [← hr, ← ht]
  have coef (F : PowerSeries ℤ) : PowerSeries.coeff 3 (F ^ 2) =
      PowerSeries.coeff 0 F * PowerSeries.coeff 3 F +
      PowerSeries.coeff 1 F * PowerSeries.coeff 2 F +
      PowerSeries.coeff 2 F * PowerSeries.coeff 1 F +
      PowerSeries.coeff 3 F * PowerSeries.coeff 0 F := by
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, add_assoc]
  have s3 : PowerSeries.coeff 3 squareThetaSeries = 0 := by
    rw [coeff_squareThetaSeries]; decide
  rw [coef, coef, s3, coeff_squareThetaSeries_small.2.2.1,
    coeff_triangularThetaSeries_small.1, coeff_triangularThetaSeries_small.2.1,
    coeff_triangularThetaSeries_small.2.2.1, coeff_triangularThetaSeries_small.2.2.2]; norm_num

end MetaMathlibExt.SquareTriangularTest
