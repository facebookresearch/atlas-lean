/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic losses in finite Perron bounds

For real `θ < 1`, `r > 0`, `q ≥ 0`, `η ≥ 1`, and `K`, the product
`exp(K (log(T^r))^θ) log(1+T^q)` is at most `(q+1) exp(2η log T / log log T)` for
all sufficiently large real `T`.
-/

open Filter

namespace MetaMathlibExt.Perron

private lemma log_power {θ : ℝ} (hθ : θ < 1) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * x ^ θ * Real.log x ≤ x := by
  have h := (isLittleO_log_rpow_rpow_atTop 1 (sub_pos.mpr hθ)).def
    (show 0 < 1 / (|K| + 1) by positivity)
  filter_upwards [h, eventually_gt_atTop 1] with x hx hx₁
  have hx₀ := zero_lt_one.trans hx₁
  have hl := Real.log_pos hx₁
  simp only [Real.rpow_one, Real.norm_of_nonneg hl.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le _)] at hx
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
  calc
    _ = K * Real.log x * x ^ θ := by ring
    _ ≤ x ^ (1 - θ) * x ^ θ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [le_abs_self K]
    _ = x := by rw [← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]

/-- If `θ < 1`, the loss `exp(K (log(x^r))^θ)` with `r > 0` is eventually at most `x^ε`
for every positive `ε`. -/
public theorem eventually_exp_log_rpow_le {θ r ε : ℝ} (hθ : θ < 1) (hr : 0 < r)
    (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.exp (K * Real.log (x ^ r) ^ θ) ≤ x ^ ε := by
  filter_upwards [Real.tendsto_log_atTop.eventually (log_power hθ (K * r ^ θ)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop (1 / ε)),
    eventually_gt_atTop 1] with x hx hlog hx₁
  have hx₀ := zero_lt_one.trans hx₁
  have hl := Real.log_pos hx₁
  change 1 / ε ≤ Real.log (Real.log x) at hlog
  have hll := (by positivity : 0 < 1 / ε).trans_le hlog
  rw [Real.log_rpow hx₀, Real.mul_rpow hr.le hl.le, ← mul_assoc, Real.rpow_def_of_pos hx₀]
  apply Real.exp_le_exp.mpr
  apply le_of_mul_le_mul_right _ hll
  refine hx.trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_right hl.le (by rwa [div_le_iff₀ hε, mul_comm] at hlog)

/-- For `θ < 1`, `r > 0`, `q ≥ 0`, and `η ≥ 1`, products of `exp(K(log(T^r))^θ)`
with `log(1+T^q)` are eventually bounded by `(q+1) exp(2η log T / log log T)`. -/
public theorem eventually_log_mul_exp_le {θ r q η : ℝ} (hθ : θ < 1) (hr : 0 < r)
    (hq : 0 ≤ q) (hη : 1 ≤ η) (K : ℝ) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ Real.exp (2 * η * Real.log T / Real.log (Real.log T)) ∧
      Real.exp (K * Real.log (T ^ r) ^ θ) * Real.log (1 + T ^ q) ≤
        (q + 1) * Real.exp (2 * η * Real.log T / Real.log (Real.log T)) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (log_power hθ (K * r ^ θ)),
    Real.tendsto_log_atTop.eventually ((isLittleO_log_rpow_rpow_atTop 2 one_pos).def one_pos),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1), eventually_ge_atTop 2]
    with T hθT hlog hL hT
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := by linarith
  have hll := Real.log_pos hL
  have hη₀ := zero_lt_one.trans_le hη
  refine ⟨Real.one_le_exp (by positivity), ?_⟩
  simp only [Real.rpow_two, Real.rpow_one, one_mul, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hl.le] at hlog
  have h₁ : Real.log (1 + T ^ q) ≤ (q + 1) * Real.log T := by
    rw [← Real.log_rpow ht]
    apply Real.log_le_log (by positivity)
    rw [Real.rpow_add_one ht.ne']
    nlinarith [Real.one_le_rpow (by linarith : 1 ≤ T) hq]
  refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, Real.log_rpow ht, Real.mul_rpow hr.le hl.le, ← mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  conv_lhs => rhs; rw [← Real.exp_log hl]
  rw [← Real.exp_add, Real.exp_le_exp, le_div_iff₀ hll, add_mul]
  nlinarith [mul_le_mul_of_nonneg_right hη hl.le]

end MetaMathlibExt.Perron
