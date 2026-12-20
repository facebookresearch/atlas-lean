/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSix
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for the sixth-power binomial congruence

The tests use `p = 11`, `k = 2`, and upper indices `5`, `7`, and `-6`.
They exercise exact equality, a nonzero remainder with the sixth-power bound,
and the additional valuation of `Ring.choose (-6) 6`.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Proposition 5
(`integers-2026-A32-prop-5`).
-/

namespace MathlibExtTest.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSix

open MetaMathlibExt

private noncomputable def remainder (n : ℤ) (k : ℕ) : ℚ :=
  let C : ℤ → ℕ → ℚ := fun x r => ((Ring.choose x r : ℤ) : ℚ)
  let b : ℕ → ℕ → ℚ := fun j i => ((j * 11).choose (i * 11) : ℚ)
  let N : ℚ := n
  let K : ℚ := k
  let X : ℚ := C (n * 11) (k * 11) - C n k -
    K * (N - K) / 2 * C n k *
      ((N - 6) * (N ^ 2 - N * K - 6 * N + K ^ 2 + 15) / 12 +
        (5 - N) * (4 - N) * (3 - N) / 6 * b 2 1 + (N - 2) * (N - 5) * (N - 4) / 6 * b 3 1 +
        (2 * K ^ 2 - 2 * K * N + N ^ 2 - 3 * N + 4) * (5 - N) / 12 * b 4 1 +
        (K + 1 - N) * (K - 1) * (N - 5) / 12 * b 4 2 +
        (N - 4) * (3 * K ^ 2 - 3 * K * N + N ^ 2 - 2 * N + 3) / 60 * b 5 1 +
        (N - K - 1) * (K - 1) * (N - 4) / 60 * b 5 2)
  X

private lemma remainder_seven : remainder 7 2 = 10146287158847812049 := by
  have h77 : Ring.choose (77 : ℤ) 22 = 10173461314258261040 := by
    change Ring.choose ((77 : ℕ) : ℤ) 22 = 10173461314258261040
    rw [Ring.choose_natCast, Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  norm_num [remainder, h77, show Ring.choose (7 : ℤ) 2 = 21 by decide,
    Nat.choose_eq_descFactorial_div_factorial]

private lemma remainder_neg_six : remainder (-6) 2 = 227689744127112177570 := by
  have hneg : Ring.choose (-66 : ℤ) 22 = 227365075426443906555 := by
    rw [Ring.choose_neg]
    change Int.negOnePow 22 • Ring.choose ((87 : ℕ) : ℤ) 22 = 227365075426443906555
    rw [Ring.choose_natCast, Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  norm_num [remainder, hneg, show Ring.choose (-6 : ℤ) 2 = 21 by decide,
    Nat.choose_eq_descFactorial_div_factorial]

example : Ring.choose (5 : ℤ) 6 = 0 ∧ remainder 5 2 = 0 := by
  have hz : Ring.choose (5 : ℤ) 6 = 0 := by decide
  have h := ringChoose_mul_prime_sub_congr_pow_six 11 2 5 (by decide) (by decide)
  change remainder 5 2 = 0 ∨ _ at h
  refine ⟨hz, h.resolve_right (fun h' => h'.1 ?_)⟩
  simp only [hz, Int.cast_zero]

example : remainder 7 2 ≠ 0 ∧ 6 ≤ padicValRat 11 (remainder 7 2) := by
  have hx : remainder 7 2 ≠ 0 := by rw [remainder_seven]; norm_num
  have h := ringChoose_mul_prime_sub_congr_pow_six 11 2 7 (by decide) (by decide)
  change remainder 7 2 = 0 ∨ _ at h
  refine ⟨hx, ?_⟩
  have hv := (h.resolve_left hx).2
  have hz : padicValRat 11 (((Ring.choose (7 : ℤ) 6 : ℤ)) : ℚ) = 0 := by
    rw [show Ring.choose (7 : ℤ) 6 = 7 by decide]
    change padicValRat 11 ((7 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat]
    norm_num [multiplicity_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 7)]
  simpa only [hz, add_zero, remainder, Nat.cast_ofNat] using hv

example : remainder (-6) 2 ≠ 0 ∧
    padicValRat 11 (((Ring.choose (-6 : ℤ) 6 : ℤ)) : ℚ) = 1 ∧
    7 ≤ padicValRat 11 (remainder (-6) 2) := by
  have hx : remainder (-6) 2 ≠ 0 := by rw [remainder_neg_six]; norm_num
  have hz : padicValRat 11 (((Ring.choose (-6 : ℤ) 6 : ℤ)) : ℚ) = 1 := by
    rw [show Ring.choose (-6 : ℤ) 6 = 462 by decide]
    change padicValRat 11 ((462 : ℕ) : ℚ) = 1
    rw [padicValRat.of_nat]
    norm_num [multiplicity_eq_of_dvd_of_not_dvd (by decide : 11 ^ 1 ∣ 462)
      (by decide : ¬ 11 ^ (1 + 1) ∣ 462)]
  have h := ringChoose_mul_prime_sub_congr_pow_six 11 2 (-6) (by decide) (by decide)
  change remainder (-6) 2 = 0 ∨ _ at h
  refine ⟨hx, hz, ?_⟩
  simpa only [hz, Int.reduceAdd, remainder, Nat.cast_ofNat] using (h.resolve_left hx).2

end MathlibExtTest.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrPowSix
