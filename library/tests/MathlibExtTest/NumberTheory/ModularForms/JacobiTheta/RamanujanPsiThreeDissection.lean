/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct

/-! # Tests for the three-dissection of Ramanujan's psi function -/

open MetaMathlibExt QPochhammer

-- The singleton residue term has exponents 6 and 3; the other term is q ψ(q⁹).
example : ((3 - 1 : ℕ) / 2) = 1 ∧ (3 ^ 2 + 3 : ℕ) / 2 = 6 ∧
    (3 ^ 2 - 3 : ℕ) / 2 = 3 ∧ (3 ^ 2 - 1 : ℕ) / 8 = 1 := by decide

-- At q = 0, every factor is one; compute the left and right values separately.
example : qPochhammerInfRaw 0 0 ^ 2 / qPochhammerInfRaw 0 0 = 1 ∧
    qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0 ^ 2 /
      (qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0) +
        (0 : ℂ) * qPochhammerInfRaw 0 0 ^ 2 / qPochhammerInfRaw 0 0 = 1 := by
  have h : qPochhammerInfRaw 0 0 = 1 := by rw [qPochhammerInfRaw_eq_tprod]; simp
  simp only [h, one_pow, div_one, one_mul, zero_mul, add_zero, and_self]

open PowerSeries in
private theorem coeff_one_inv_of_constant_one (A : ℚ⟦X⟧) (h : constantCoeff A = 1) :
    coeff 1 A⁻¹ = -coeff 1 A := by
  have hmul : coeff 1 (A * A⁻¹) = 0 := by
    rw [PowerSeries.mul_inv_cancel A (by simp [h])]
    simp
  simp only [coeff_one_mul, constantCoeff_inv, h, inv_one, mul_one] at hmul
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact hmul

open PowerSeries in
-- In the formal products, every Eₖ with k > 1 has zero linear coefficient. Thus the
-- first term on the right contributes zero and the term multiplied by X contributes +1.
example :
    let E (k : ℕ) := PowerSeries.map (Int.castRingHom ℚ) (qEulerProduct k)
    coeff 1 (E 2 ^ 2 * (E 1)⁻¹) = 1 ∧
      coeff 1 (E 6 * E 9 ^ 2 * (E 3 * E 18)⁻¹ + X * (E 18 ^ 2 * (E 9)⁻¹)) = 1 := by
  intro E
  have h₀ (k : ℕ) (hk : 0 < k) : constantCoeff (E k) = 1 := by
    change constantCoeff (PowerSeries.map (Int.castRingHom ℚ) (qEulerProduct k)) = 1
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      constantCoeff_qEulerProduct hk]
    simp
  have h₁ : coeff 1 (E 1) = -1 := by
    change coeff 1 (PowerSeries.map (Int.castRingHom ℚ) (qEulerProduct 1)) = -1
    rw [coeff_map, qEulerProduct_one, ← show pentagonal (1 : ℤ) = 1 by norm_num [pentagonal_def],
      coeff_pentagonalSeries_pentagonal]
    norm_num [Int.coe_negOnePow]
  have he (k : ℕ) (hk : 1 < k) : coeff 1 (E k) = 0 := by
    change coeff 1 (PowerSeries.map (Int.castRingHom ℚ) (qEulerProduct k)) = 0
    rw [coeff_map, qEulerProduct_eq_expand k (by omega), coeff_expand_of_not_dvd]
    · simp
    · exact fun h => (not_le_of_gt hk) (Nat.le_of_dvd (by decide) h)
  have hd₀ : constantCoeff (E 3 * E 18) = 1 := by simp [h₀]
  have hd₁ : coeff 1 (E 3 * E 18) = 0 := by simp [coeff_one_mul, he]
  constructor
  · rw [coeff_one_mul, coeff_one_inv_of_constant_one _ (h₀ 1 (by decide))]
    norm_num [h₀, h₁, he, coeff_one_pow]
  · rw [map_add, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff, coeff_one_mul,
      coeff_one_inv_of_constant_one _ hd₀]
    norm_num [coeff_one_mul, coeff_one_pow, h₀, he, hd₀, hd₁]

-- Client: the sign and factor of q agree with the public identity on the open disk.
example (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfRaw (q ^ 2) (q ^ 2) ^ 2 / qPochhammerInfRaw q q =
      qPochhammerInfRaw (q ^ 6) (q ^ 6) * qPochhammerInfRaw (q ^ 9) (q ^ 9) ^ 2 /
        (qPochhammerInfRaw (q ^ 3) (q ^ 3) * qPochhammerInfRaw (q ^ 18) (q ^ 18)) +
      q * (qPochhammerInfRaw (q ^ 18) (q ^ 18) ^ 2 / qPochhammerInfRaw (q ^ 9) (q ^ 9)) := by
  simpa only [mul_div_assoc] using ramanujanPsi_three_dissection q hq

-- Client: the center of the disk is allowed in the public identity.
example : qPochhammerInfRaw 0 0 ^ 2 / qPochhammerInfRaw 0 0 =
    qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0 ^ 2 /
      (qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0) := by
  simpa using ramanujanPsi_three_dissection 0 (by simp)
