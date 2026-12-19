/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMemLucasAverageSetOfQEqOneOrNegOne
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for integral averages of Lucas sequences with `Q = ±1`

For `Q = 1`, the pairs with `P = 5`, `7`, `9`, `12` and `4` exercise every clause of
`mem_lucasAverageSet_of_q_eq_one`, both signs of `P ≡ ±1 (mod 6)` included. For `Q = -1`, the
pairs with `P = 1`, `3`, `10` and `6` exercise every clause of
`mem_lucasAverageSet_of_q_eq_neg_one`. The general forms are applied where the wanted statements
do not reach: `mem_lucasAverageSet_of_q_eq_one_of_dvd_discr` at `t = 1` and at `t = 3`, and
`mem_lucasAverageSet_of_q_eq_neg_one_of_dvd_discr` at `t = 1`.
-/

namespace MathlibExtTest.NumberTheory.Recurrences
namespace LucasPeriodAverageMemLucasAverageSetOfQEqOneOrNegOne

open MetaMathlibExt

-- For `P ≥ 3` the roots of `x ^ 2 - P x + 1` have different absolute values.
private theorem nondegenerate (p : ℕ) (hp : 3 ≤ p) : IsNondegenerateLucasPair p 1 := by
  refine ⟨one_ne_zero, ?_⟩
  intro a b hab habmul hf
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at habmul
    exact one_ne_zero (Int.cast_eq_zero.mp habmul.symm)
  have hnorm := hf.norm_eq_one
  rw [norm_div] at hnorm
  have heq : ‖a‖ = ‖b‖ := (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hb0)).mp hnorm
  have hmul : ‖a‖ * ‖b‖ = 1 := by
    rw [← norm_mul, habmul]
    norm_num
  have hb : ‖b‖ = 1 := by nlinarith [norm_nonneg b]
  have hle : ‖((p : ℤ) : ℂ)‖ ≤ 2 := by
    rw [← hab]
    calc
      ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      _ = 2 := by rw [heq, hb]; norm_num
  have hle' : (p : ℝ) ≤ 2 := by
    simpa only [Int.cast_natCast, Complex.norm_natCast] using hle
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

private theorem eq_of_dvd_prime {t ℓ : ℕ} (ht : t.Prime) (hℓ : ℓ.Prime) (h : ℓ ∣ t) : ℓ = t :=
  (Nat.prime_dvd_prime_iff_eq hℓ ht).mp h

private def p5 : LucasSequenceParams := ⟨5, 1, by decide⟩
private def p7 : LucasSequenceParams := ⟨7, 1, by decide⟩
private def p9 : LucasSequenceParams := ⟨9, 1, by decide⟩
private def p12 : LucasSequenceParams := ⟨12, 1, by decide⟩
private def p4 : LucasSequenceParams := ⟨4, 1, by decide⟩

private theorem p5_nd : IsNondegenerateLucasPair p5.p p5.q := nondegenerate 5 (by decide)
private theorem p7_nd : IsNondegenerateLucasPair p7.p p7.q := nondegenerate 7 (by decide)
private theorem p9_nd : IsNondegenerateLucasPair p9.p p9.q := nondegenerate 9 (by decide)
private theorem p12_nd : IsNondegenerateLucasPair p12.p p12.q := nondegenerate 12 (by decide)
private theorem p4_nd : IsNondegenerateLucasPair p4.p p4.q := nondegenerate 4 (by decide)

-- (i): `3 ∣ P - 2` for `P = 5`.
example : 3 ∈ lucasAverageSet p5 ∧ lucasAllAveragesIntegral p5 3 :=
  (mem_lucasAverageSet_of_q_eq_one p5 rfl p5_nd).1 3 (by decide) ⟨1, rfl⟩ fun ℓ hℓ h => by
    rw [eq_of_dvd_prime Nat.prime_three hℓ h]
    decide

-- (ii) with `P ≡ -1 (mod 6)`: `7 ∣ P ^ 2 - 4 = 21` for `P = 5`, so `2 · 3 · 7` is good.
example : 42 ∈ lucasAverageSet p5 ∧ lucasAllAveragesIntegral p5 42 :=
  ((mem_lucasAverageSet_of_q_eq_one p5 rfl p5_nd).2.1 7 ⟨3, rfl⟩ (by decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide) 0 0).1
    (Or.inr (by decide))

-- (ii) with `P ≡ 1 (mod 6)`: `5 ∣ P ^ 2 - 4 = 45` for `P = 7`, so `2 · 3 · 5` is good.
example : 30 ∈ lucasAverageSet p7 ∧ lucasAllAveragesIntegral p7 30 :=
  ((mem_lucasAverageSet_of_q_eq_one p7 rfl p7_nd).2.1 5 ⟨2, rfl⟩ (by decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide) 0 0).1
    (Or.inl (by decide))

-- (ii) with `P ≡ 3 (mod 6)`: `7 ∣ P ^ 2 - 4 = 77` for `P = 9`, so `2 ^ 2 · 3 · 7` is good.
example : 84 ∈ lucasAverageSet p9 ∧ lucasAllAveragesIntegral p9 84 :=
  ((mem_lucasAverageSet_of_q_eq_one p9 rfl p9_nd).2.1 7 ⟨3, rfl⟩ (by decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide) 0 0).2.1 (by decide)

-- (ii) with `P ≡ 0 (mod 12)`: `5 ∣ P ^ 2 - 4 = 140` for `P = 12`, so `2 ^ 2 · 3 · 5` is good.
example : 60 ∈ lucasAverageSet p12 ∧ lucasAllAveragesIntegral p12 60 :=
  ((mem_lucasAverageSet_of_q_eq_one p12 rfl p12_nd).2.1 5 ⟨2, rfl⟩ (by decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide) 0 0).2.2 (by decide)

-- (iii): for `P = 4`, `2 ^ 2 · 3` is good, with `3 ∣ P ^ 2 - 4 = 12`, and so is `2 ^ 2`.
example : 12 ∈ lucasAverageSet p4 ∧ lucasAllAveragesIntegral p4 12 :=
  (mem_lucasAverageSet_of_q_eq_one p4 rfl p4_nd).2.2 3 ⟨1, rfl⟩
    (fun ℓ hℓ h => by rw [eq_of_dvd_prime Nat.prime_three hℓ h]; decide) 0 (by decide)

example : 4 ∈ lucasAverageSet p4 ∧ lucasAllAveragesIntegral p4 4 :=
  (mem_lucasAverageSet_of_q_eq_one p4 rfl p4_nd).2.2 1 ⟨0, rfl⟩
    (fun ℓ hℓ h => absurd (Nat.le_of_dvd one_pos h) (by have := hℓ.two_le; omega)) 0
    (by decide)

-- The general form for `Q = 1`: (i) at `t = 1`, and (ii) at `t = 3`, which the wanted statement
-- excludes (its prime factors must be at least `5`), and at `t = 1`.
example : 1 ∈ lucasAverageSet p5 ∧ lucasAllAveragesIntegral p5 1 :=
  (mem_lucasAverageSet_of_q_eq_one_of_dvd_discr p5 rfl p5_nd).1 1 odd_one
    (fun ℓ hℓ h => absurd (Nat.le_of_dvd one_pos h) (by have := hℓ.two_le; omega))

-- `3 ∣ P ^ 2 - 4 = 21` for `P = 5`, so `2 · 3 · 3` is good.
example : 18 ∈ lucasAverageSet p5 ∧ lucasAllAveragesIntegral p5 18 :=
  ((mem_lucasAverageSet_of_q_eq_one_of_dvd_discr p5 rfl p5_nd).2.1 3 ⟨1, rfl⟩
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime Nat.prime_three hℓ h; decide) 0 0).1
    (Or.inr (by decide))

example : 6 ∈ lucasAverageSet p7 ∧ lucasAllAveragesIntegral p7 6 :=
  ((mem_lucasAverageSet_of_q_eq_one_of_dvd_discr p7 rfl p7_nd).2.1 1 odd_one
    (fun ℓ hℓ h => absurd (Nat.le_of_dvd one_pos h) (by have := hℓ.two_le; omega)) 0 0).1
    (Or.inl (by decide))

private def m1 : LucasSequenceParams := ⟨1, -1, by decide⟩
private def m3 : LucasSequenceParams := ⟨3, -1, by decide⟩
private def m10 : LucasSequenceParams := ⟨10, -1, by decide⟩
private def m6 : LucasSequenceParams := ⟨6, -1, by decide⟩

-- (i): for the Fibonacci sequence, `5 ∣ D = 5`, so `2 ^ 3 · 3 · 5` is good.
example : 120 ∈ lucasAverageSet m1 ∧ lucasAllAveragesIntegral m1 120 :=
  (mem_lucasAverageSet_of_q_eq_neg_one m1 rfl 5 (by decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide) 0 0).1
    (Or.inl (by decide))

-- (ii): for `P = 3`, `13 ∣ D = 13`, so `2 · 3` and `2 ^ 2 · 3 · 13` are good.
example : 6 ∈ lucasAverageSet m3 ∧ lucasAllAveragesIntegral m3 6 ∧
    156 ∈ lucasAverageSet m3 ∧ lucasAllAveragesIntegral m3 156 :=
  (mem_lucasAverageSet_of_q_eq_neg_one m3 rfl 13 (by decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide) 0 0).2.1 (by decide)

-- (iii): for `P = 10 ≡ -2 (mod 12)`, `13 ∣ D = 104`, so `2 ^ 2 · 13` and `2 ^ 3 · 3 · 13` are
-- good.
example : 52 ∈ lucasAverageSet m10 ∧ lucasAllAveragesIntegral m10 52 ∧
    312 ∈ lucasAverageSet m10 ∧ lucasAllAveragesIntegral m10 312 :=
  (mem_lucasAverageSet_of_q_eq_neg_one m10 rfl 13 (by decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide) 0 0).2.2.1
    (Or.inr (by decide))

-- (iv): for `P = 6`, `5 ∣ D = 40`, so `2 ^ 2 · 3 · 5` and `2 ^ 2 · 5` are good.
example : 60 ∈ lucasAverageSet m6 ∧ lucasAllAveragesIntegral m6 60 :=
  (mem_lucasAverageSet_of_q_eq_neg_one m6 rfl 5 (by decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide)
    (fun ℓ hℓ h => by
      obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide) 0 1).2.2.2 (by decide)

example : 20 ∈ lucasAverageSet m6 ∧ lucasAllAveragesIntegral m6 20 :=
  (mem_lucasAverageSet_of_q_eq_neg_one m6 rfl 5 (by decide)
    (fun ℓ hℓ h => by obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide)
    (fun ℓ hℓ h => by
      obtain rfl := eq_of_dvd_prime (by norm_num) hℓ h; decide) 0 0).2.2.2 (by decide)

-- The general form at `t = 1`: `2 ^ 3 · 3` for the Fibonacci sequence and `2 ^ 2` for `P = 6`.
example : 24 ∈ lucasAverageSet m1 ∧ lucasAllAveragesIntegral m1 24 :=
  (mem_lucasAverageSet_of_q_eq_neg_one_of_dvd_discr m1 rfl 1
    (fun ℓ hℓ h => absurd (Nat.le_of_dvd one_pos h) (by have := hℓ.two_le; omega))
    (fun ℓ hℓ h => absurd (Nat.le_of_dvd one_pos h) (by have := hℓ.two_le; omega)) 0 0).1
    (Or.inl (by decide))

example : 4 ∈ lucasAverageSet m6 ∧ lucasAllAveragesIntegral m6 4 :=
  (mem_lucasAverageSet_of_q_eq_neg_one_of_dvd_discr m6 rfl 1
    (fun ℓ hℓ h => absurd (Nat.le_of_dvd one_pos h) (by have := hℓ.two_le; omega))
    (fun ℓ hℓ h => absurd (Nat.le_of_dvd one_pos h) (by have := hℓ.two_le; omega)) 0 0).2.2.2
    (by decide)

end LucasPeriodAverageMemLucasAverageSetOfQEqOneOrNegOne
end MathlibExtTest.NumberTheory.Recurrences
