/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.DiscreteWeights
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # One-site bounds for the discrete product vectors

The radial coefficient increases with derivative at most `1/n`: after rescaling, the
bound is `u exp(-u) ≤ 1`. Its transform `(1-a)/(1+a)` is decreasing with neighboring
values differing by at most `2/n`.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Filter
open scoped Topology

/-- The one-site factor of the finite-subset weight at nonnegative radius `i`. -/
@[expose] noncomputable def radialFactor (n i : ℕ) : ℝ :=
  (1 - siteCoefficient n i) / (1 + siteCoefficient n i)

private noncomputable def coef (n : ℕ) (t : ℝ) := Real.exp (-(n : ℝ) * Real.exp (-t / n))

private theorem cpos (n : ℕ) (t : ℝ) : 0 < coef n t := Real.exp_pos _

private theorem coef_deriv {n : ℕ} (hn : 0 < n) (t : ℝ) :
    HasDerivAt (coef n) (Real.exp (-t / n) * coef n t) t := by
  have h := (((hasDerivAt_id t).neg.div_const (n : ℝ)).exp.const_mul (-(n : ℝ))).exp
  convert h using 1
  · rfl
  · change Real.exp (-t / n) * coef n t = coef n t * (-(n : ℝ) * (Real.exp (-t / n) * (-1 / n)))
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']

private theorem coef_slope {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    |coef n x - coef n y| ≤ (1 / n) * |x - y| := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd (z : ℝ) : ‖deriv (coef n) z‖ ≤ 1 / n := by
    rw [(coef_deriv hn z).deriv, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (cpos n z)),
      le_div_iff₀ hpos]
    let u := (n : ℝ) * Real.exp (-z / n)
    have hu : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    calc
      _ = u / Real.exp u := by simp [u, coef, neg_mul, Real.exp_neg, div_eq_mul_inv]; ring
      _ ≤ 1 := (div_le_one (Real.exp_pos _)).mpr hu
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (coef_deriv hn z).differentiableAt) (fun z _ => hd z)
    (Set.mem_univ y) (Set.mem_univ x)

private theorem coef_mono (n : ℕ) : Monotone (coef n) := by
  intro x y h
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _)))
    (neg_nonpos.mpr (Nat.cast_nonneg _))

private theorem factor_eq (n i : ℕ) : radialFactor n i = (1 - coef n i) / (1 + coef n i) := by
  simp [coef, siteCoefficient, radialFactor]

/-- The radial factor lies in the closed unit interval. -/
theorem radialFactor_mem (n i : ℕ) : 0 ≤ radialFactor n i ∧ radialFactor n i ≤ 1 := by
  have ha := cpos n i
  have hb : coef n i ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) (Real.exp_pos _).le)
  rw [factor_eq]
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private theorem ratio_diff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 - a) / (1 + a) - (1 - b) / (1 + b) = 2 * (b - a) / ((1 + a) * (1 + b)) := by
  field_simp
  ring

/-- One-site weights are nonincreasing in their distance from zero. -/
theorem radialFactor_antitone (n : ℕ) : Antitone (radialFactor n) := by
  intro i j hij
  apply sub_nonneg.mp
  rw [factor_eq, factor_eq, ratio_diff (cpos n _) (cpos n _)]
  have h := coef_mono n (show (i : ℝ) ≤ j by exact_mod_cast hij)
  exact div_nonneg (by linarith) (mul_nonneg (by linarith [cpos n i]) (by linarith [cpos n j]))

/-- Changing a radius by one changes the product-vector factor by at most `2/n`. -/
theorem radialFactor_step {n : ℕ} (hn : 0 < n) (i : ℕ) :
    radialFactor n i - radialFactor n (i + 1) ≤ 2 / n := by
  have h := coef_slope hn ((i : ℝ) + 1) i
  rw [add_sub_cancel_left, abs_one, mul_one] at h
  have hdiff := (le_abs_self _).trans h
  have hm := coef_mono n (show (i : ℝ) ≤ i + 1 by linarith)
  rw [factor_eq, factor_eq, Nat.cast_add_one, ratio_diff (cpos n _) (cpos n _)]
  apply le_trans (div_le_self (by linarith) ?_)
  · simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 2)
  · nlinarith [cpos n i, cpos n (i + 1), mul_pos (cpos n i) (cpos n (i + 1))]

/-- For fixed positive `n`, the one-site factors tend to zero at large radius. -/
theorem radialFactor_tail {n : ℕ} (hn : 0 < n) : Tendsto (radialFactor n) atTop (𝓝 0) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hp)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt
  have he : Tendsto (fun i : ℕ => Real.exp (-(i : ℝ) / n)) atTop (𝓝 0) := by
    convert hpow using 1
    funext i
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have ha : Tendsto (fun i : ℕ => coef n i) atTop (𝓝 1) := by
    simpa [coef] using ((he.const_mul (-(n : ℝ))).rexp)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub ha).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add ha) (by norm_num)
  convert h using 1
  · funext i; exact factor_eq n i
  · norm_num

/-- The factor at a fixed radius tends to one along the positive integers. -/
theorem radialFactor_head (i : ℕ) : Tendsto (fun n => radialFactor n i) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => Real.exp (-(i : ℝ) / n)) atTop (𝓝 1) := by
    simpa using (hn.const_div_atTop (-(i : ℝ))).rexp
  have ha : Tendsto (fun n : ℕ => coef n i) atTop (𝓝 0) := by
    simpa [coef, Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1) hn he)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub ha).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add ha) (by norm_num)
  convert h using 1
  · funext n; exact factor_eq n i
  · norm_num

end MathlibExt.GroupTheory.JuschenkoMonod
