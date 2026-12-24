/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MultiplicativeSignMeanValueErdosProblem239
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Tests for mean values of multiplicative sign functions

The Liouville function `λ(n) = (-1)^Ω(n)` is completely multiplicative and has a mean value. The
sign that is `-1` exactly on `n ≡ 2 [MOD 4]` is multiplicative on coprime arguments only (it is `1`
at `8` but `-1 * 1` at `2` and `4`), and it also has a mean value. The constant sign `1` has a mean
value too.
-/

namespace MathlibExtTest.NumberTheory.MultiplicativeSignMeanValueErdosProblem239

open Filter Topology MathlibExt.NumberTheory.MultiplicativeSignMeanValueErdosProblem239Wanted

/-- The Liouville function `λ(n) = (-1)^Ω(n)` has a mean value. -/
private theorem liouville_mean_exists :
    ∃ L : ℝ, Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ ArithmeticFunction.cardFactors n) / N) atTop (𝓝 L) := by
  refine multiplicativeSignMeanConverges_holds
    (fun n => (-1 : ℝ) ^ ArithmeticFunction.cardFactors n) (by simp) (fun m n h => ?_)
    (fun _ _ => neg_one_pow_eq_or ℝ _)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [(Nat.coprime_zero_left _).mp h]
    simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(Nat.coprime_zero_right _).mp h]
    simp
  rw [ArithmeticFunction.cardFactors_mul hm.ne' hn.ne', pow_add]

/-- The sign that is `-1` exactly on `n ≡ 2 [MOD 4]`. -/
private def twoModFourSign (n : ℕ) : ℝ := if n % 4 = 2 then -1 else 1

/-- `twoModFourSign` is not completely multiplicative. -/
private theorem twoModFourSign_not_completely_multiplicative :
    twoModFourSign (2 * 4) ≠ twoModFourSign 2 * twoModFourSign 4 := by
  norm_num [twoModFourSign]

private theorem twoModFourSign_mul {m n : ℕ} (h : Nat.Coprime m n) :
    twoModFourSign (m * n) = twoModFourSign m * twoModFourSign n := by
  have hodd : m % 2 = 1 ∨ n % 2 = 1 := by
    by_contra hc
    have h2 : 2 ∣ Nat.gcd m n := Nat.dvd_gcd (by omega) (by omega)
    rw [h] at h2
    omega
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  unfold twoModFourSign
  rw [Nat.mul_mod]
  rcases hm with hm | hm | hm | hm <;> rcases hn with hn | hn | hn | hn <;>
    first | (exfalso; omega) | (simp only [hm, hn]; norm_num)

/-- A multiplicative but not completely multiplicative sign has a mean value. -/
private theorem twoModFourSign_mean_exists :
    ∃ L : ℝ, Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, twoModFourSign n) / N) atTop (𝓝 L) :=
  multiplicativeSignMeanConverges_holds twoModFourSign (by norm_num [twoModFourSign])
    (fun _ _ h => twoModFourSign_mul h)
    (fun _ _ => by unfold twoModFourSign; split_ifs <;> simp)

/-- The constant sign `1` has a mean value. -/
private theorem one_mean_exists :
    ∃ L : ℝ, Tendsto (fun N : ℕ => (∑ _ ∈ Finset.Icc 1 N, (1 : ℝ)) / N) atTop (𝓝 L) :=
  multiplicativeSignMeanConverges_holds (fun _ => 1) rfl (fun _ _ _ => (mul_one 1).symm)
    (fun _ _ => Or.inl rfl)

end MathlibExtTest.NumberTheory.MultiplicativeSignMeanValueErdosProblem239
