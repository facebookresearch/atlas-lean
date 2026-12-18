/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenModel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Square-root staffing asymptotics of the reciprocal Erlang C integral -/

public section

open MeasureTheory Filter Real Set
open scoped Topology

namespace ProbabilityTheory

-- The exponential change of variable x = exp(y/k) - 1, with k the square root of load.
private noncomputable abbrev remainder (k y : ℝ) := k ^ 2 * (exp (y / k) - 1 - y / k)
private noncomputable def scaled (β k y : ℝ) :=
  k * (exp (y / k) - 1) * exp (β * y - remainder k y)

private lemma change_variable (β : ℝ) {k : ℝ} (hk : 0 < k) :
    (∫ x in Ioi (0 : ℝ), k ^ 2 * x * (1 + x) ^ (k ^ 2 + β * k - 1) * exp (-(k ^ 2 * x))) =
      ∫ y in Ioi (0 : ℝ), scaled β k y := by
  let f (y : ℝ) := exp (y / k) - 1
  have image : f '' Ioi 0 = Ioi 0 := by
    simp only [f, div_eq_inv_mul]
    change ((fun z : ℝ ↦ z - 1) ∘ exp ∘ (fun y ↦ k⁻¹ * y)) '' Ioi 0 = _
    rw [image_comp, image_comp, image_const_mul_Ioi_zero (inv_pos.mpr hk), image_exp_Ioi,
      image_sub_const_Ioi, exp_zero, sub_self]
  have hd (y : ℝ) : HasDerivAt f (exp (y / k) / k) y := by
    convert (((hasDerivAt_id y).div_const k).exp.sub_const 1) using 1 <;> simp [f, div_eq_mul_inv]
  have hmono : Monotone f := fun x y h ↦ sub_le_sub_right (exp_le_exp.mpr
    (div_le_div_of_nonneg_right h hk.le)) _
  let g (x : ℝ) := k ^ 2 * x * (1 + x) ^ (k ^ 2 + β * k - 1) * exp (-(k ^ 2 * x))
  change (∫ x in Ioi 0, g x) = _
  have subst := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun y (_ : y ∈ Ioi 0) ↦ (hd y).hasDerivWithinAt) (hmono.monotoneOn _) g
  rw [image] at subst
  rw [subst]
  apply setIntegral_congr_fun measurableSet_Ioi; intro y _
  dsimp only [f, g, scaled, remainder]; rw [smul_eq_mul]
  rw [show 1 + (exp (y / k) - 1) = exp (y / k) by ring, rpow_def_of_pos (exp_pos _), log_exp]
  calc _ = k * (exp (y / k) - 1) *
        (exp (y / k) * exp (y / k * (k ^ 2 + β * k - 1)) *
          exp (-(k ^ 2 * (exp (y / k) - 1)))) := by
          field_simp
    _ = _ := by rw [← exp_add, ← exp_add]; congr 2; field_simp; ring

private lemma remainder_limit {y : ℝ} (hy : 0 < y) :
    Tendsto (fun k : ℝ ↦ remainder k y) atTop (𝓝 (y ^ 2 / 2)) := by
  -- Taylor expansion at zero keeps the quadratic term after multiplication by k².
  have ht := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero.comp
    (tendsto_id.const_div_atTop y)
  have h := (ht.const_mul (y ^ 2)).add_const (y ^ 2 / 2)
  rw [mul_zero, zero_add] at h
  apply h.congr'; filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  dsimp [Function.comp_def, remainder]; norm_num [Finset.sum_range_succ, Nat.factorial]
  field_simp; ring

private lemma scaled_limit (β : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun k ↦ scaled β k y) atTop (𝓝 (y * exp (β * y - y ^ 2 / 2))) := by
  have h := remainder_limit hy
  have hlin := (h.div_atTop tendsto_id).const_add y
  rw [add_zero] at hlin
  have hpre : Tendsto (fun k : ℝ ↦ k * (exp (y / k) - 1)) atTop (𝓝 y) := by
    apply hlin.congr'; filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    dsimp [remainder]; field_simp; ring
  exact hpre.mul ((tendsto_const_nhds.sub h).rexp)

-- A single Gaussian envelope works for all k ≥ 1 and all y > 0.
private lemma scaled_bound (β : ℝ) {k y : ℝ} (hk : 1 ≤ k) (hy : 0 < y) :
    ‖scaled β k y‖ ≤ exp ((β + 1) ^ 2) * (y * exp (-(1 / 4 : ℝ) * y ^ 2)) := by
  have hk' : 0 < k := by linarith
  have hz := (div_pos hy hk').le
  have hquad := Real.quadratic_le_exp_of_nonneg hz
  have hrem : y ^ 2 / 2 ≤ remainder k y := by
    calc y ^ 2 / 2 = k ^ 2 * ((y / k) ^ 2 / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg k)
  have hpre : exp (y / k) - 1 ≤ y / k * exp (y / k) := by
    have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (y / k)) (exp_pos (y / k)).le
    rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at h; linarith
  have hpre' : k * (exp (y / k) - 1) ≤ y * exp (y / k) :=
    (mul_le_mul_of_nonneg_left hpre hk'.le).trans_eq (by field_simp)
  have hz' : y / k ≤ y := (div_le_self hy.le hk)
  have hpos : 0 ≤ exp (y / k) - 1 := sub_nonneg.mpr (one_le_exp hz)
  rw [scaled, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hk'.le hpos) (exp_pos _).le)]
  calc _ ≤ y * exp (y / k) * exp (β * y - remainder k y) :=
          mul_le_mul_of_nonneg_right hpre' (exp_pos _).le
    _ = y * exp (y / k + (β * y - remainder k y)) := by rw [exp_add]; ring
    _ ≤ y * exp ((β + 1) ^ 2 + -(1 / 4 : ℝ) * y ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hy.le; apply exp_le_exp.mpr
          nlinarith [sq_nonneg (β + 1 - y / 2)]
    _ = _ := by rw [exp_add]; ring

private lemma normal_tail_ratio (β : ℝ) :
    (∫ y in Ioi (0 : ℝ), exp (β * y - y ^ 2 / 2)) =
      BerryEsseenModel.normalCDF β / gaussianPDFReal 0 1 β := by
  let φ := gaussianPDFReal 0 1
  have ratio (y : ℝ) : exp (β * y - y ^ 2 / 2) = φ (β - y) / φ β := by
    apply (eq_div_iff (gaussianPDFReal_pos 0 1 β one_ne_zero).ne').mpr
    simp only [φ, gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
    rw [mul_left_comm, ← exp_add]; congr 2; ring
  have shift := (volume.measurePreserving_sub_left β).setIntegral_preimage_emb
    (MeasurableEquiv.subLeft β).measurableEmbedding φ (Iio β)
  rw [preimage_const_sub_Iio, sub_self] at shift
  simp_rw [ratio]; rw [integral_div, shift, ← integral_Iic_eq_integral_Iio]
  rw [BerryEsseenModel.normalCDF, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _
    one_ne_zero, ENNReal.toReal_ofReal (integral_nonneg fun t ↦ gaussianPDFReal_nonneg 0 1 t)]

-- Integrating the derivative of the tilted Gaussian separates the boundary term 1.
private lemma gaussian_first_integral {β : ℝ} (hβ : 0 < β) :
    (∫ y in Ioi (0 : ℝ), y * exp (β * y - y ^ 2 / 2)) =
      1 + β * BerryEsseenModel.normalCDF β / gaussianPDFReal 0 1 β := by
  let G (y : ℝ) := exp (β * y - y ^ 2 / 2)
  have hg (y : ℝ) : G y ≤ exp (β ^ 2) * exp (-(1 / 4 : ℝ) * y ^ 2) := by
    rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg (β - y / 2)]
  have hi : IntegrableOn G (Ioi 0) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (exp (β ^ 2))).integrableOn.mono'
      (by dsimp [G]; fun_prop) (ae_of_all _ fun y ↦ by simpa [G, Real.norm_eq_abs] using hg y)
  have hyi : IntegrableOn (fun y ↦ y * G y) (Ioi 0) := by
    apply ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (exp (β ^ 2))).integrableOn.mono' (by dsimp [G]; fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt hy) (exp_pos _).le), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg y) (le_of_lt hy)
  have ht : Tendsto G atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp; apply tendsto_atBot_mono' atTop _ tendsto_neg_atTop_atBot
    filter_upwards [eventually_ge_atTop (2 * (β + 1))] with y hy
    have : 0 ≤ y := by linarith
    change β * y - y ^ 2 / 2 ≤ -y; nlinarith [mul_nonneg this (sub_nonneg.mpr hy)]
  have hd (y : ℝ) : HasDerivAt G (β * G y - y * G y) y := by
    dsimp only [G]; convert (((hasDerivAt_id y).const_mul β).sub
      (((hasDerivAt_id y).pow 2).div_const 2)).exp using 1 <;> simp; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun y _ ↦ hd y)
    ((hi.const_mul β).sub hyi) ht
  rw [integral_sub (hi.const_mul β) hyi, integral_const_mul] at h
  simp only [G, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, exp_zero,
    zero_sub, normal_tail_ratio] at h
  rw [mul_div_assoc]; linarith

/-- **Laplace limit of the Erlang C integral.**
For a fixed safety coefficient $\beta>0$, let $s=a+\beta\sqrt a$ at real offered load $a>0$.
As $a\to\infty$, the integral $\int_0^\infty ax(1+x)^{s-1}e^{-ax}\,dx$ tends to
$1+\beta\Phi(\beta)/\varphi(\beta)$, where $\Phi$ and $\varphi$ are the standard normal
distribution function and density.

Source: A. J. E. M. Janssen, J. S. H. van Leeuwaarden and B. Zwart, *Refining Square Root
Staffing by Expanding Erlang C*, [§2, (2.5) and Theorem 3, and §6.2, (6.5)](https://nuhagphp.univie.ac.at/janssen/data/p166.pdf#page=4),
for the reciprocal integral at real server levels and its fixed-$\beta$ asymptotics. -/
theorem erlangC_integral_limit {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun a : ℝ ↦ ∫ x in Ioi (0 : ℝ), a * x * (1 + x) ^ (a + β * √a - 1) * exp (-(a * x)))
      atTop (𝓝 (1 + β * BerryEsseenModel.normalCDF β / gaussianPDFReal 0 1 β)) := by
  let b (y : ℝ) := exp ((β + 1) ^ 2) * (y * exp (-(1 / 4 : ℝ) * y ^ 2))
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (F := fun k y : ℝ ↦ scaled β k y) b
    (Eventually.of_forall fun k ↦ by dsimp [scaled, remainder]; fun_prop)
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
        exact scaled_bound β hk hy)
    ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _).integrableOn
    (by filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with y hy
        exact scaled_limit β hy)
  rw [gaussian_first_integral hβ] at h
  apply (h.comp tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  simpa only [Function.comp_apply, sq_sqrt ha.le] using (change_variable β (sqrt_pos.mpr ha)).symm

end ProbabilityTheory
