/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.FourthEulerThreeDissection
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-! # Extracting the third residue class of the fourth Euler quotient -/

namespace MetaMathlibExt.FourthEulerThreeDissectionTest

open PowerSeries
local notation "𝔣" => qEulerProduct
local notation "E" => expand 3 (by decide)

private noncomputable abbrev quotient := 𝔣 4 * invOfUnit (𝔣 1) 1
private noncomputable abbrev den := 𝔣 1 ^ 4 * 𝔣 6 ^ 2 * 𝔣 12 ^ 2
private noncomputable abbrev a := 𝔣 1 * 𝔣 4 * 𝔣 6 ^ 6
private noncomputable abbrev b := 𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 12 ^ 3
private noncomputable abbrev c := 𝔣 1 * 𝔣 2 * 𝔣 6 ^ 3 * 𝔣 12 ^ 3
private noncomputable abbrev invDen := invOfUnit den 1

private lemma dissection : quotient = E (a * invDen) + X ^ 1 * E (b * invDen) +
    X ^ 2 * E (2 * c * invDen) := by
  have hd : constantCoeff den = 1 := by simp (disch := decide) [den, constantCoeff_qEulerProduct]
  have h₁ := invOfUnit_mul (𝔣 1) 1 (constantCoeff_qEulerProduct (by decide))
  have hD : E invDen * E den = 1 := by
    rw [← map_mul, invDen, invOfUnit_mul _ _ hd, map_one]
  have clear : E den * 𝔣 4 = 𝔣 1 * (E a + X ^ 1 * E b + X ^ 2 * E (2 * c)) := by
    simp only [den, a, b, c, map_mul, map_pow, map_ofNat, pow_one]
    simp (disch := decide) only [expand_qEulerProduct]; norm_num1
    linear_combination f4_div_f1_dissection
  calc
    quotient = (E den * 𝔣 4) * invOfUnit (𝔣 1) 1 * E invDen := by
      rw [show E den * 𝔣 4 * invOfUnit (𝔣 1) 1 * E invDen = (E invDen * E den) * quotient by
        dsimp only [quotient]; ring, hD, one_mul]
    _ = (E a + X ^ 1 * E b + X ^ 2 * E (2 * c)) * E invDen := by
      rw [clear]; linear_combination (E a + X ^ 1 * E b + X ^ 2 * E (2 * c)) * E invDen * h₁
    _ = _ := by simp only [map_mul]; ring

private lemma class_two (n : ℕ) : coeff (3 * n + 2) quotient = 2 * coeff n (c * invDen) := by
  rw [dissection]
  simp only [map_add, coeff_X_pow_mul', coeff_expand]
  split_ifs <;> simp_all <;> try omega
  rw [mul_assoc, two_mul, map_add, two_mul]

-- All coefficients in this residue class are even, and degree two shows that four would be false.
example (n : ℕ) : 2 ∣ coeff (3 * n + 2) quotient := ⟨_, class_two n⟩

example : coeff 2 quotient = 2 := by
  rw [show 2 = 3 * 0 + 2 by decide, class_two, coeff_zero_eq_constantCoeff_apply]
  simp (disch := decide) [c, invDen, constantCoeff_qEulerProduct]

end MetaMathlibExt.FourthEulerThreeDissectionTest
