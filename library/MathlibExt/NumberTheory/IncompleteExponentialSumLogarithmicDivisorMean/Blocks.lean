/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.IncompleteExponentialSumLogarithmicDivisorMean.Reciprocal
public import MathlibExt.NumberTheory.IncompleteExponentialSumLogarithmicDivisorMean.Smoothing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Summing the reciprocal blocks

The smoothing length is twice the cube root of the amplitude divided by the block scale.
Halving the endpoint pays for one block from the logarithmic and geometric terms of a
single bound for the initial segment.
-/

namespace MetaMathlibExt.LogarithmicDivisorMean

open Finset Real
open Complex (I)

private lemma frequencies {x M : ℝ} (hx : 0 < x) (hM : 50 ≤ M) (q : ℕ) (hq : 1 ≤ q) :
    ‖∑ i ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
      Complex.exp (2 * (π : ℂ) * I * ((q * (x / i) : ℝ) : ℂ))‖ ≤
        3.75 * √(x / M) * √q + 10 * √(M ^ 3 / x) / √q := by
  have mp : 0 < M := by linarith
  have qp : (0 : ℝ) < q := by exact_mod_cast hq
  simp_rw [← mul_div_assoc]
  refine (norm_reciprocal_block (mul_pos qp hx) hM).trans (le_of_eq ?_)
  rw [mul_div_assoc, sqrt_mul qp.le,
    show M ^ 3 / (q * x) = M ^ 3 / x / q by ring,
    sqrt_div (by positivity : 0 ≤ M ^ 3 / x)]
  ring

private lemma block {x X M : ℝ} (hx : X ^ 3 = x) (hX : 50 ≤ X) (hM : X ≤ M) :
    |∑ i ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, (Int.fract (x / i) - 1 / 2)| ≤
      3 * X + 10 * √(M ^ 3 / x) := by
  have Xp : 0 < X := by linarith
  have xp : 0 < x := hx ▸ pow_pos Xp 3
  have mp := Xp.trans_le hM
  let h := 2 * X / M
  have hp : 0 < h := by unfold h; positivity
  have h₁ : h * ((Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) / 2 ≤ 1.02 * X := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (card_block mp.le) hp.le)
      (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    unfold h
    field_simp
    nlinarith
  have h₂ : √(x / M) * √(1 / (π * h)) ≤ 0.4 * X := by
    rw [← sqrt_mul (by positivity), sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    unfold h
    rw [← hx]
    field_simp
    nlinarith [pi_gt_d4]
  have h₃ : (4 * (3.75 * √(x / M)) * √(1 / (π * h)) + 3 * (10 * √(M ^ 3 / x))) / π ≤
      1.98 * X + 10 * √(M ^ 3 / x) := by
    rw [div_le_iff₀ pi_pos]
    linarith [sqrt_nonneg (M ^ 3 / x), mul_le_mul_of_nonneg_left pi_gt_d4.le Xp.le,
      mul_le_mul_of_nonneg_left pi_gt_d4.le (sqrt_nonneg (M ^ 3 / x))]
  refine (abs_sum_fract_sub_half _ (fun i : ℕ => x / i) hp (b := 3.75 * √(x / M))
    (c := 10 * √(M ^ 3 / x)) (by positivity) (by positivity)
    (frequencies xp (hX.trans hM))).trans ?_
  linarith

private lemma trivial {x y : ℝ} (hy : 0 ≤ y) :
    |∑ i ∈ Ioc 0 ⌊y⌋₊, (Int.fract (x / i) - 1 / 2)| ≤ y / 2 := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (1 / 2) ?_).trans ?_)
  · intro i _
    exact abs_le.mpr ⟨by linarith [Int.fract_nonneg (x / i)],
      by linarith [Int.fract_lt_one (x / i)]⟩
  · rw [Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
    linarith [Nat.floor_le hy]

private lemma pay_block {x X M : ℝ} (Xp : 0 < X) (mp : 0 < M) :
    (X + 4.4 * X * (log M - log X) + 5.5 * √(M ^ 3 / x)) +
        (3 * X + 10 * √(M ^ 3 / x)) ≤
      X + 4.4 * X * (log (2 * M) - log X) + 5.5 * √((2 * M) ^ 3 / x) := by
  have hs : √((2 * M) ^ 3 / x) = √8 * √(M ^ 3 / x) := by
    rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    congr 1
    ring
  have ht : 2.82 ≤ √(8 : ℝ) := le_sqrt_of_sq_le (by norm_num)
  rw [hs, log_mul (by norm_num) mp.ne']
  linarith [sqrt_nonneg (M ^ 3 / x), mul_le_mul_of_nonneg_right ht (sqrt_nonneg (M ^ 3 / x)),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le Xp.le]

private lemma initial {x X : ℝ} (hx : X ^ 3 = x) (hX : 50 ≤ X) (n : ℕ) :
    ∀ y : ℝ, X ≤ y → ⌊y⌋₊ = n →
      |∑ i ∈ Ioc 0 n, (Int.fract (x / i) - 1 / 2)| ≤
        X + 4.4 * X * (log y - log X) + 5.5 * √(y ^ 3 / x) := by
  have Xp : 0 < X := by linarith
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy hn
    subst n
    have yp := Xp.trans_le hy
    by_cases h : y < 2 * X
    · refine (trivial yp.le).trans ?_
      have hl : 0 ≤ 4.4 * X * (log y - log X) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (log_le_log Xp hy))
      linarith [sqrt_nonneg (y ^ 3 / x)]
    let M := y / 2
    have hm : X ≤ M := by unfold M; linarith
    have mp := Xp.trans_le hm
    have he : 2 * M = y := by unfold M; ring
    have lt : ⌊M⌋₊ < ⌊y⌋₊ := (Nat.floor_lt mp.le).mpr (by linarith [Nat.lt_floor_add_one y])
    have h₁ := ih _ lt M hm rfl
    have h₂ := block hx hX hm
    have h₃ := pay_block (x := x) Xp mp
    rw [he] at h₂ h₃
    rw [← sum_Ioc_consecutive _ (Nat.zero_le _) lt.le]
    exact (abs_add_le ..).trans ((add_le_add h₁ h₂).trans h₃)

private lemma small_budget {t : ℝ} (ht : log 4 ≤ t) (hu : t ≤ 12) :
    exp (t / 6) + 2.35 / 1.58 ≤ 2.1 * t := by
  have h₁ := exp_one_lt_d9
  have h₂ : exp 2 ≤ 7.4 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_pos 1]
  have h₃ : exp (t / 6) ^ 3 = exp (t / 2) := by
    rw [← exp_nat_mul, show (↑(3 : ℕ) : ℝ) * (t / 6) = t / 2 by push_cast; ring]
  by_cases ha : t ≤ 2
  · have he : exp (t / 6) ≤ 1.4 := by
      by_contra! h
      have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.4) h.le 3
      rw [h₃] at h'
      linarith [exp_le_exp.mpr (show t / 2 ≤ 1 by linarith)]
    rw [log_four_eq] at ht
    linarith [log_two_gt_d9]
  by_cases hb : t ≤ 4
  · have he : exp (t / 6) ≤ 2 := by
      by_contra! h
      have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h.le 3
      rw [h₃] at h'
      linarith [exp_le_exp.mpr (show t / 2 ≤ 2 by linarith)]
    linarith
  by_cases hc : t ≤ 6
  · linarith [exp_le_exp.mpr (show t / 6 ≤ 1 by linarith)]
  linarith [exp_le_exp.mpr (show t / 6 ≤ 2 by linarith)]

private lemma large_budget {x X : ℝ} (xp : 0 < x) (hx : X ^ 3 = x) (hX : X = exp (log x / 3))
    (ht : 12 ≤ log x) :
    2 * |∑ i ∈ Ioc 0 ⌊√x⌋₊, (Int.fract (x / i) - 1 / 2)| + 2.35 ≤ 2.1 * log x * X := by
  have h₅ : 50 ≤ X := by
    rw [hX]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71)
      (show 2.71 ≤ exp 1 by linarith [exp_one_gt_d9]) 4
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith [exp_le_exp.mpr (show 4 ≤ log x / 3 by linarith)]
  have Xp : 0 < X := by linarith
  have hy : X ≤ √x := by
    apply le_sqrt_of_sq_le
    nlinarith [mul_nonneg (sq_nonneg X) (show 0 ≤ X - 1 by linarith)]
  have hlog : log X = log x / 3 := by rw [hX, log_exp]
  have h₁ := initial hx h₅ _ _ hy rfl
  rw [log_sqrt xp.le, hlog] at h₁
  have h₂ : √((√x) ^ 3 / x) ≤ 0.37 * X := by
    have hl : log (√((√x) ^ 3 / x)) = log x / 4 := by
      rw [log_sqrt (by positivity), log_div (by positivity) xp.ne', log_pow, log_sqrt xp.le]
      push_cast
      ring
    have hle : exp (log x / 4 + 1) ≤ X := by rw [hX, exp_le_exp]; linarith
    rw [exp_add, ← hl, exp_log (by positivity)] at hle
    linarith [mul_le_mul_of_nonneg_right exp_one_gt_d9.le (sqrt_nonneg ((√x) ^ 3 / x))]
  linarith [mul_le_mul_of_nonneg_right ht Xp.le]

/-- For `x ≥ 4`, twice the absolute value of the sum of `fract (x / i) - 1/2` over
`1 ≤ i ≤ √x`, plus `2.35`, is at most `2.1 log x · exp (log x / 3)`. -/
public theorem sawtooth_budget {x : ℝ} (hx : 4 ≤ x) :
    2 * |∑ i ∈ Icc 1 ⌊√x⌋₊, (Int.fract (x / i) - 1 / 2)| + 2.35 ≤
      2.1 * log x * exp (log x / 3) := by
  have xp : 0 < x := by linarith
  have hp := exp_pos (log x / 3)
  have he : exp (log x / 3) ^ 3 = x := by
    rw [← exp_nat_mul, show (↑(3 : ℕ) : ℝ) * (log x / 3) = log x by push_cast; ring, exp_log xp]
  rw [show Icc 1 ⌊√x⌋₊ = Ioc 0 ⌊√x⌋₊ by ext; simp only [mem_Icc, mem_Ioc]; omega]
  rcases le_total 12 (log x) with ht | ht
  · exact large_budget xp he rfl ht
  have hl : 1.58 ≤ exp (log x / 3) := by
    by_contra! h
    have := pow_le_pow_left₀ hp.le h.le 3
    linarith
  have hy : √x = exp (log x / 6) * exp (log x / 3) := by
    rw [← exp_add, show log x / 6 + log x / 3 = log √x by rw [log_sqrt xp.le]; ring,
      exp_log (by positivity)]
  have hb := mul_le_mul_of_nonneg_right (small_budget (log_le_log (by norm_num) hx) ht) hp.le
  have h₁ := trivial (x := x) (sqrt_nonneg x)
  linarith

end MetaMathlibExt.LogarithmicDivisorMean
