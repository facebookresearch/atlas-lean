/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProduct
import MathlibExt.NumberTheory.RamanujanOrderSixteenComplete

/-!
# Tests for `MathlibExt.NumberTheory.RamanujanOrderSixteenComplete`

Nonzero positive instantiations for every public theorem and lemma in
`MathlibExt.NumberTheory.RamanujanOrderSixteenComplete`, together with a negative boundary test
showing that `lambert_order_sixteen_weight_n` fails outside the unit disk (`q = 2`).
-/

namespace MetaMathlibExtTest

open MetaMathlibExt
open MetaMathlibExt.QPochhammer

/-! ### Positive tests -/

private lemma norm_half_lt_one : ‖(1 / 2 : ℂ)‖ < 1 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
  norm_num

/-- Nonzero positive test for `lambert_order_sixteen_weight_n` at `q = 1 / 2`. -/
example :
    (∑' n : ℕ, ((n : ℂ) + 1) *
        ((1 / 2 : ℂ) ^ (n + 1) - (1 / 2 : ℂ) ^ (7 * (n + 1)) -
          (1 / 2 : ℂ) ^ (9 * (n + 1)) + (1 / 2 : ℂ) ^ (15 * (n + 1))) /
          (1 - (1 / 2 : ℂ) ^ (16 * (n + 1)))) =
      (1 / 2 : ℂ) * qPochhammerInfRaw ((1 / 2 : ℂ) ^ 16) ((1 / 2 : ℂ) ^ 16) ^ 2 *
          qPochhammerInfRaw ((1 / 2 : ℂ) ^ 8) ((1 / 2 : ℂ) ^ 8) ^ 2 *
          (qPochhammerInfRaw ((1 / 2 : ℂ) ^ 6) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 10) ((1 / 2 : ℂ) ^ 16)) /
        (qPochhammerInfRaw (1 / 2 : ℂ) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 7) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 9) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 15) ((1 / 2 : ℂ) ^ 16)) ^ 2 ∧
    (∑' n : ℕ, ((n : ℂ) + 1) *
        ((1 / 2 : ℂ) ^ (3 * (n + 1)) - (1 / 2 : ℂ) ^ (5 * (n + 1)) -
          (1 / 2 : ℂ) ^ (11 * (n + 1)) + (1 / 2 : ℂ) ^ (13 * (n + 1))) /
          (1 - (1 / 2 : ℂ) ^ (16 * (n + 1)))) =
      (1 / 2 : ℂ) ^ 3 * qPochhammerInfRaw ((1 / 2 : ℂ) ^ 16) ((1 / 2 : ℂ) ^ 16) ^ 2 *
          qPochhammerInfRaw ((1 / 2 : ℂ) ^ 8) ((1 / 2 : ℂ) ^ 8) ^ 2 *
          (qPochhammerInfRaw ((1 / 2 : ℂ) ^ 2) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 14) ((1 / 2 : ℂ) ^ 16)) /
        (qPochhammerInfRaw ((1 / 2 : ℂ) ^ 3) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 5) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 11) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 13) ((1 / 2 : ℂ) ^ 16)) ^ 2 :=
  lambert_order_sixteen_weight_n (1 / 2) norm_half_lt_one

/-- Nonzero positive test for `lambert_order_sixteen_legendre_three` at `q = 1 / 2`. -/
example :
    (∑' n : ℕ, (jacobiSym ((n : ℤ) + 1) 3 : ℂ) *
        ((1 / 2 : ℂ) ^ (n + 1) - (1 / 2 : ℂ) ^ (7 * (n + 1)) -
          (1 / 2 : ℂ) ^ (9 * (n + 1)) + (1 / 2 : ℂ) ^ (15 * (n + 1))) /
          (1 - (1 / 2 : ℂ) ^ (16 * (n + 1)))) =
      (1 / 2 : ℂ) * qPochhammerInfRaw ((1 / 2 : ℂ) ^ 8) ((1 / 2 : ℂ) ^ 8) ^ 2 *
          qPochhammerInfRaw ((1 / 2 : ℂ) ^ 48) ((1 / 2 : ℂ) ^ 48) *
          (qPochhammerInfRaw ((1 / 2 : ℂ) ^ 6) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 10) ((1 / 2 : ℂ) ^ 16)) *
          (qPochhammerInfRaw (1 / 2 : ℂ) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 7) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 9) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 15) ((1 / 2 : ℂ) ^ 16)) /
        (qPochhammerInfRaw ((1 / 2 : ℂ) ^ 16) ((1 / 2 : ℂ) ^ 16) *
          (qPochhammerInfRaw ((1 / 2 : ℂ) ^ 3) ((1 / 2 : ℂ) ^ 48) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 21) ((1 / 2 : ℂ) ^ 48) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 27) ((1 / 2 : ℂ) ^ 48) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 45) ((1 / 2 : ℂ) ^ 48))) ∧
    (∑' n : ℕ, (jacobiSym ((n : ℤ) + 1) 3 : ℂ) *
        ((1 / 2 : ℂ) ^ (3 * (n + 1)) - (1 / 2 : ℂ) ^ (5 * (n + 1)) -
          (1 / 2 : ℂ) ^ (11 * (n + 1)) + (1 / 2 : ℂ) ^ (13 * (n + 1))) /
          (1 - (1 / 2 : ℂ) ^ (16 * (n + 1)))) =
      (1 / 2 : ℂ) ^ 3 * qPochhammerInfRaw ((1 / 2 : ℂ) ^ 8) ((1 / 2 : ℂ) ^ 8) ^ 2 *
          qPochhammerInfRaw ((1 / 2 : ℂ) ^ 48) ((1 / 2 : ℂ) ^ 48) *
          (qPochhammerInfRaw ((1 / 2 : ℂ) ^ 2) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 14) ((1 / 2 : ℂ) ^ 16)) *
          (qPochhammerInfRaw ((1 / 2 : ℂ) ^ 3) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 5) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 11) ((1 / 2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 13) ((1 / 2 : ℂ) ^ 16)) /
        (qPochhammerInfRaw ((1 / 2 : ℂ) ^ 16) ((1 / 2 : ℂ) ^ 16) *
          (qPochhammerInfRaw ((1 / 2 : ℂ) ^ 9) ((1 / 2 : ℂ) ^ 48) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 15) ((1 / 2 : ℂ) ^ 48) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 33) ((1 / 2 : ℂ) ^ 48) *
            qPochhammerInfRaw ((1 / 2 : ℂ) ^ 39) ((1 / 2 : ℂ) ^ 48))) :=
  lambert_order_sixteen_legendre_three (1 / 2) norm_half_lt_one

/-- Nonzero positive test for `lambert_odd_order_sixteen_eq_continuedFraction` at `q = 1 / 2`. -/
example :
    let q : ℂ := 1 / 2
    let E : ℂ := q ^ 4 * qPochhammerInfRaw (q ^ 32) (q ^ 32) ^ 4 /
      qPochhammerInfRaw (q ^ 16) (q ^ 16) ^ 2
    let I₁ : ℂ := q *
      (qPochhammerInfRaw (q ^ 6) (q ^ 32) * qPochhammerInfRaw (q ^ 26) (q ^ 32)) /
      (qPochhammerInfRaw (q ^ 10) (q ^ 32) * qPochhammerInfRaw (q ^ 22) (q ^ 32))
    let I₂ : ℂ := q ^ 3 *
      (qPochhammerInfRaw (q ^ 2) (q ^ 32) * qPochhammerInfRaw (q ^ 30) (q ^ 32)) /
      (qPochhammerInfRaw (q ^ 14) (q ^ 32) * qPochhammerInfRaw (q ^ 18) (q ^ 32))
    (∑' k : ℕ, (q ^ (3 * (2 * k + 1)) + q ^ (5 * (2 * k + 1))) / (1 - q ^ (16 * (2 * k + 1))) -
        ∑' k : ℕ, (q ^ (11 * (2 * k + 1)) + q ^ (13 * (2 * k + 1))) /
          (1 - q ^ (16 * (2 * k + 1)))) = E * (I₁ + 1 / I₁) ∧
    (∑' k : ℕ, (q ^ (2 * k + 1) + q ^ (7 * (2 * k + 1))) / (1 - q ^ (16 * (2 * k + 1))) -
        ∑' k : ℕ, (q ^ (9 * (2 * k + 1)) + q ^ (15 * (2 * k + 1))) /
          (1 - q ^ (16 * (2 * k + 1)))) = E * (I₂ + 1 / I₂) :=
  lambert_odd_order_sixteen_eq_continuedFraction (1 / 2) norm_half_lt_one

/-- Nonzero positive test for `lambert_order_sixteen_sine_eq_jacobiThetaOne` at `τ = I`,
`z = 1`. -/
example :
    let τ : ℂ := Complex.I
    let z : ℂ := 1
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
    let θ : ℂ → ℂ := fun w => jacobiThetaOneSine w (16 * τ) (by simp [τ])
    let πτ : ℂ := Real.pi * τ
    (∑' n : ℕ, (q ^ (n + 1) - q ^ (7 * (n + 1)) - q ^ (9 * (n + 1)) + q ^ (15 * (n + 1))) /
        (1 - q ^ (16 * (n + 1))) * Complex.sin (2 * ((n : ℂ) + 1) * z)) =
      -(deriv θ 0 * θ (8 * πτ) * θ (6 * πτ) * θ (2 * z)) /
        (4 * θ (z + πτ) * θ (z - πτ) * θ (z + 7 * πτ) * θ (z - 7 * πτ)) ∧
    (∑' n : ℕ, (q ^ (3 * (n + 1)) - q ^ (5 * (n + 1)) - q ^ (11 * (n + 1)) +
          q ^ (13 * (n + 1))) / (1 - q ^ (16 * (n + 1))) * Complex.sin (2 * ((n : ℂ) + 1) * z)) =
      -(deriv θ 0 * θ (2 * πτ) * θ (8 * πτ) * θ (2 * z)) /
        (4 * θ (z + 3 * πτ) * θ (z - 3 * πτ) * θ (z + 5 * πτ) * θ (z - 5 * πτ)) :=
  lambert_order_sixteen_sine_eq_jacobiThetaOne Complex.I 1 (by simp) (by simp [Real.pi_pos])

/-- Positive tests for `jacobiThetaOneSine_zero` and `jacobiThetaOneSine_neg`. -/
example : jacobiThetaOneSine 0 Complex.I (by simp) = 0 :=
  jacobiThetaOneSine_zero Complex.I (by simp)

example :
    jacobiThetaOneSine (-1) Complex.I (by simp) = -jacobiThetaOneSine 1 Complex.I (by simp) :=
  jacobiThetaOneSine_neg 1 Complex.I (by simp)

/-! ### Negative boundary test -/

private lemma qPochhammerInfRaw_eq_one_of_two_le_norm {a Q : ℂ} (ha : 2 ≤ ‖a‖)
    (hQ : 2 ≤ ‖Q‖) : qPochhammerInfRaw a Q = 1 := by
  rw [qPochhammerInfRaw_eq_tprod]
  apply tprod_eq_one_of_not_multipliable
  rintro ⟨p, hp⟩
  have h1 : Filter.Tendsto (fun n : ℕ => ‖∏ i ∈ Finset.range n, (1 - a * Q ^ i)‖)
      Filter.atTop (nhds ‖p‖) :=
    hp.tendsto_prod_nat.norm
  have h2 : Filter.Tendsto (fun n : ℕ => ‖∏ i ∈ Finset.range (n + 1), (1 - a * Q ^ i)‖)
      Filter.atTop (nhds ‖p‖) :=
    h1.comp (Filter.tendsto_add_atTop_nat 1)
  have h3 : Filter.Tendsto (fun n : ℕ => ‖∏ i ∈ Finset.range (n + 2), (1 - a * Q ^ i)‖)
      Filter.atTop (nhds ‖p‖) :=
    h1.comp (Filter.tendsto_add_atTop_nat 2)
  have hterm : ∀ n : ℕ, 1 ≤ ‖1 - a * Q ^ n‖ := fun n => by
    have hge : 2 ≤ ‖a * Q ^ n‖ := by
      rw [norm_mul, norm_pow]
      exact ha.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith)))
    have htri := norm_sub_norm_le (a * Q ^ n) (1 : ℂ)
    rw [norm_sub_rev, norm_one] at htri
    linarith
  have hterm_succ : ∀ n : ℕ, 3 ≤ ‖1 - a * Q ^ (n + 1)‖ := fun n => by
    have hge : 4 ≤ ‖a * Q ^ (n + 1)‖ := by
      rw [norm_mul, norm_pow, pow_succ]
      have h1' : 1 ≤ ‖Q‖ ^ n := one_le_pow₀ (by linarith)
      have h2' : 2 ≤ ‖Q‖ ^ n * ‖Q‖ := by nlinarith
      nlinarith
    have htri := norm_sub_norm_le (a * Q ^ (n + 1)) (1 : ℂ)
    rw [norm_sub_rev, norm_one] at htri
    linarith
  have hge1 : ∀ n : ℕ, 1 ≤ ‖∏ i ∈ Finset.range n, (1 - a * Q ^ i)‖ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, norm_mul]
      exact one_le_mul_of_one_le_of_one_le ih (hterm n)
  have hge3 : ∀ n : ℕ, 3 * ‖∏ i ∈ Finset.range (n + 1), (1 - a * Q ^ i)‖ ≤
      ‖∏ i ∈ Finset.range (n + 2), (1 - a * Q ^ i)‖ := fun n => by
    rw [Finset.prod_range_succ (n := n + 1), norm_mul, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (hterm_succ n) (norm_nonneg _)
  have hp1 : 1 ≤ ‖p‖ := ge_of_tendsto h1 (Filter.Eventually.of_forall hge1)
  have hp3 : 3 * ‖p‖ ≤ ‖p‖ := le_of_tendsto_of_tendsto (h2.const_mul 3) h3
    (Filter.Eventually.of_forall hge3)
  linarith

/-- Negative boundary test: when `‖q‖ < 1` fails at `q = 2`, the first identity of
`lambert_order_sixteen_weight_n` fails (the LHS has nonpositive real part while the RHS equals
`2`). -/
example :
    (∑' n : ℕ, ((n : ℂ) + 1) *
        ((2 : ℂ) ^ (n + 1) - (2 : ℂ) ^ (7 * (n + 1)) -
          (2 : ℂ) ^ (9 * (n + 1)) + (2 : ℂ) ^ (15 * (n + 1))) /
          (1 - (2 : ℂ) ^ (16 * (n + 1)))) ≠
      (2 : ℂ) * qPochhammerInfRaw ((2 : ℂ) ^ 16) ((2 : ℂ) ^ 16) ^ 2 *
          qPochhammerInfRaw ((2 : ℂ) ^ 8) ((2 : ℂ) ^ 8) ^ 2 *
          (qPochhammerInfRaw ((2 : ℂ) ^ 6) ((2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((2 : ℂ) ^ 10) ((2 : ℂ) ^ 16)) /
        (qPochhammerInfRaw (2 : ℂ) ((2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((2 : ℂ) ^ 7) ((2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((2 : ℂ) ^ 9) ((2 : ℂ) ^ 16) *
            qPochhammerInfRaw ((2 : ℂ) ^ 15) ((2 : ℂ) ^ 16)) ^ 2 := by
  have h2_8 : 2 ≤ ‖(2 : ℂ) ^ 8‖ := by norm_num
  have h2_16 : 2 ≤ ‖(2 : ℂ) ^ 16‖ := by norm_num
  have hp : ∀ k : ℕ, 1 ≤ k → qPochhammerInfRaw ((2 : ℂ) ^ k) ((2 : ℂ) ^ 16) = 1 :=
    fun k hk => by
    refine qPochhammerInfRaw_eq_one_of_two_le_norm ?_ h2_16
    rw [norm_pow, Complex.norm_ofNat]
    exact le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) hk)
  have hp1 : qPochhammerInfRaw (2 : ℂ) ((2 : ℂ) ^ 16) = 1 := by
    simpa only [pow_one] using hp 1 (by decide)
  have hp8 : qPochhammerInfRaw ((2 : ℂ) ^ 8) ((2 : ℂ) ^ 8) = 1 :=
    qPochhammerInfRaw_eq_one_of_two_le_norm h2_8 h2_8
  rw [hp 16 (by decide), hp8, hp 6 (by decide), hp 10 (by decide), hp1,
    hp 7 (by decide), hp 9 (by decide), hp 15 (by decide)]
  norm_num only
  let f : ℕ → ℝ := fun n =>
    ((n : ℝ) + 1) *
      ((2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ (7 * (n + 1)) -
        (2 : ℝ) ^ (9 * (n + 1)) + (2 : ℝ) ^ (15 * (n + 1))) /
        (1 - (2 : ℝ) ^ (16 * (n + 1)))
  have hcast : (∑' n : ℕ, ((n : ℂ) + 1) *
      ((2 : ℂ) ^ (n + 1) - (2 : ℂ) ^ (7 * (n + 1)) -
        (2 : ℂ) ^ (9 * (n + 1)) + (2 : ℂ) ^ (15 * (n + 1))) /
        (1 - (2 : ℂ) ^ (16 * (n + 1)))) = ((∑' n : ℕ, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    dsimp only [f]
    push_cast
    rfl
  have hf_le : ∀ n : ℕ, f n ≤ 0 := fun n => by
    dsimp only [f]
    set m : ℕ := n + 1
    have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le n)
    have hden : 1 - (2 : ℝ) ^ (16 * m) < 0 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (16 * m) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have hnum : 0 ≤ ((n : ℝ) + 1) *
        ((2 : ℝ) ^ m - (2 : ℝ) ^ (7 * m) - (2 : ℝ) ^ (9 * m) + (2 : ℝ) ^ (15 * m)) := by
      have hfac : (2 : ℝ) ^ m - (2 : ℝ) ^ (7 * m) - (2 : ℝ) ^ (9 * m) + (2 : ℝ) ^ (15 * m) =
          ((2 : ℝ) ^ (8 * m) - 1) * ((2 : ℝ) ^ (7 * m) - (2 : ℝ) ^ m) := by
        have h1 : (2 : ℝ) ^ (8 * m) * (2 : ℝ) ^ (7 * m) = (2 : ℝ) ^ (15 * m) := by
          rw [← pow_add, show 8 * m + 7 * m = 15 * m by ring]
        have h2 : (2 : ℝ) ^ (8 * m) * (2 : ℝ) ^ m = (2 : ℝ) ^ (9 * m) := by
          rw [← pow_add, show 8 * m + m = 9 * m by ring]
        linear_combination -h1 + h2
      rw [hfac]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * m) := one_le_pow₀ (by norm_num)
      have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (7 * m) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    exact div_nonpos_of_nonneg_of_nonpos hnum hden.le
  have htsum_le : ∑' n : ℕ, f n ≤ 0 := by
    by_cases hs : Summable f
    · exact tsum_nonpos hf_le
    · rw [tsum_eq_zero_of_not_summable hs]
  intro h
  rw [hcast] at h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.re_ofNat] at hre
  linarith

end MetaMathlibExtTest
