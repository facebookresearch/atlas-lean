/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.SmoothedProgression

/-!
# An exponential error for the first mean in progressions

Take the logarithm of the height to be the square root of the logarithm
of the cutoff. This balances the truncation error with the contribution
of the shifted line. A smaller exponential rate absorbs the polynomial loss.
-/

open Filter PerronKernel Real DirichletCharacter
noncomputable section

namespace ArithmeticFunction.vonMangoldt

private lemma decay {a : ℝ} (ha : 0 < a) :
    ∀ᶠ y : ℝ in atTop, y ^ 2 * exp (-a * y) ≤ exp (-(a / 2) * y) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (a / 2) (by positivity)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with y hy
  rw [rpow_two] at hy
  rw [show -a * y = -(a / 2) * y + -(a / 2) * y by ring, exp_add, ← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le hy.le

private lemma bound {x y a C : ℝ} (hy : 4 ≤ y) (hx : 0 < x) (he : Real.log x = y ^ 2)
    (ha : a ≤ 1) (hC : 0 < C) (hdec : y ^ 2 * exp (-a * y) ≤ exp (-(a / 2) * y)) :
    let c := 1 + 1 / y ^ 2
    let d := 1 - a / y
    let M := C * y ^ 2
    let T := exp y
    (M + 1 / (c - 1)) * (12 * x ^ c / T) + (2 * M * x ^ d * π + 8 * M * x ^ c / T^2)
        + (12 * x ^ c / T + 2 * π) ≤
      ((C + 1) * 12 * exp 1 + (2 * C * π + 8 * C * exp 1) + (12 * exp 1 + 2 * π)) *
        x * exp (-(a / 2) * y) := by
  dsimp only
  have hp : 0 < y := by linarith
  have hy' : 1 ≤ y ^ 2 := by nlinarith
  have hc : x ^ (1 + 1 / y ^ 2) = x * exp 1 := by
    rw [rpow_def_of_pos hx, mul_add, mul_one, exp_add, exp_log hx, he]
    field_simp
  have hd : x ^ (1 - a / y) = x * exp (-a * y) := by
    rw [rpow_def_of_pos hx, mul_sub, mul_one, sub_eq_add_neg, exp_add, exp_log hx, he]
    congr 2
    field_simp
  let E := exp (-(a / 2) * y)
  have h₁ : y ^ 2 / exp y ≤ E := by
    rw [div_eq_mul_inv, ← exp_neg]
    refine le_trans ?_ hdec
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (sq_nonneg y)
  have h₂ : y ^ 2 / exp y ^ 2 ≤ E := by
    exact (div_le_div_of_nonneg_left (sq_nonneg y) (exp_pos _)
      (by nlinarith [one_le_exp hp.le])).trans h₁
  have h₃ : 1 / exp y ≤ E := (div_le_div_of_nonneg_right hy' (exp_pos y).le).trans h₁
  have h₄ : 1 ≤ x * E := by
    have hxe : exp y ≤ x := (exp_le_exp.mpr (show y ≤ Real.log x by rw [he]; nlinarith)).trans_eq
      (exp_log hx)
    rw [mul_comm]
    exact (div_le_iff₀ hx).mp ((one_div_le_one_div_of_le (exp_pos _) hxe).trans h₃)
  rw [hc, hd, add_sub_cancel_left, one_div_one_div]
  have h₅ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (C + 1) * 12 * exp 1 * x by positivity)
  have h₆ := mul_le_mul_of_nonneg_left hdec (show 0 ≤ 2 * C * π * x by positivity)
  have h₇ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8 * C * exp 1 * x by positivity)
  have h₈ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 12 * exp 1 * x by positivity)
  have h₉ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2 * π by positivity)
  unfold E at *
  convert (add_le_add (add_le_add h₅ (add_le_add h₆ h₇)) (add_le_add h₈ h₉)) using 1 <;> ring

/-- For each $B>0$ there are $0<b ≤ 1$ and $K>0$ such that for all sufficiently large real
$x$, every positive $q ≤ (\log x)^B$, and every unit class modulo $q$, the normalized first
mean of the von Mangoldt function in that class differs from $x/(2φ(q))$ by at most
$Kx\exp(-b\sqrt{\log x})$. -/
public theorem exists_firstMean_error {B : ℝ} (hB : 0 < B) :
    ∃ b K : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ Real.log x ^ B → ∀ r : ZMod q, IsUnit r →
        |firstMean (residueClass r) x - x / (2 * q.totient)| ≤
          K * x * exp (-b * √(Real.log x)) := by
  obtain ⟨a, C, ha, hu, hC, hL⟩ := exists_uniform_strip (show 0 < 2 * B by positivity)
  refine ⟨a / 2, (C + 1) * 12 * exp 1 + (2 * C * π + 8 * C * exp 1) + (12 * exp 1 + 2 * π),
    by positivity, by linarith, by positivity, ?_⟩
  have hlim := tendsto_sqrt_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually (eventually_ge_atTop 4),
    hlim.eventually hL, hlim.eventually (decay ha)] with x hx hy hl hdec
  let y := √(Real.log x)
  change 4 ≤ y at hy
  have hp : 0 < y := by linarith
  have he : Real.log x = y ^ 2 := (sq_sqrt (log_nonneg hx)).symm
  have hT : 4 ≤ exp y := by linarith [add_one_le_exp y]
  have hd : 1 / 2 ≤ 1 - a / y := by
    have h : a / y ≤ 1 / 2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  have hc : 1 < 1 + 1 / y ^ 2 := lt_add_of_pos_right _ (by positivity)
  have hcu : 1 / y ^ 2 ≤ 1 / y := one_div_le_one_div_of_le hp (by nlinarith)
  have hcu' : 1 + 1 / y ^ 2 ≤ 2 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hy]
  intro q _ hq r hr
  rw [he, ← rpow_natCast_mul (by positivity : 0 ≤ y)] at hq
  norm_num at hq
  refine le_trans (smoothed_progression hr hx hd (by linarith [div_pos ha hp]) hc hcu' hT
    (show 0 ≤ C * y ^ 2 by positivity) ?_) (bound hy (by linarith) he (by linarith) hC hdec)
  intro χ s ht h₁ h₂
  exact hl hq χ s ht h₁ (h₂.trans (add_le_add le_rfl hcu))

end ArithmeticFunction.vonMangoldt
