/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.WeberSchwarzian
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Weber41Cusp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex

/-!
# Guillera's degree-41 modular equation on the upper half-plane

`P41_weberF_sq`: for every `z` in the upper half-plane, `P(𝔣(z)², 𝔣(41 z)²) = 0`.

Proof outline. Near the cusp put `s = 1/𝔣(z)²` and `W(z) = 1/(s⁴¹ b(s))` with the cusp branch `b`
of `exists_cusp_branch`, so `P(𝔣(z)², W(z)) = 0`. `invariant_transport` and
`schwarzian_weberF_sq` give the Schwarzian equation for `W`; `W e^{2πi·41z/24} → 1` from
`b 0 = 1` and `tendsto_weberF_mul`; `eqOn_weberF_sq_forty_one` gives `W = 𝔣(41 ·)²` on a
half-plane `Im z > Y`. The identity theorem on the connected upper half-plane extends
`P(𝔣(z)², 𝔣(41 z)²) = 0` to all `z`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex Filter
open scoped Real Topology
open MathlibExt.Analysis.Ramanujan.ReciprocalPi1103 PolyCert

noncomputable section

-- The upper half-plane is open.
private theorem isOpen_upperSet : IsOpen upperSet :=
  isOpen_lt continuous_const Complex.continuous_im

-- A polynomial in two holomorphic functions is holomorphic.
private theorem differentiableOn_evalM (L : List Mono) {f g : ℂ → ℂ} {s : Set ℂ}
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) :
    DifferentiableOn ℂ (fun z => evalM L (f z) (g z)) s := by
  induction L with
  | nil => simp [evalM]
  | cons m L ih =>
    simp only [evalM_cons]
    exact (((differentiableOn_const _).mul (hf.pow _)).mul (hg.pow _)).add ih

-- A complex number of norm larger than `2` is not a twelfth root of `64`.
private theorem pow_twelve_ne_of_two_lt {w : ℂ} (hw : 2 < ‖w‖) : w ^ 12 ≠ 64 := by
  intro h
  have h1 : ‖w‖ ^ 12 = 64 := by rw [← norm_pow, h]; norm_num
  have h2 : (2 : ℝ) ^ 12 < ‖w‖ ^ 12 := by gcongr
  norm_num at h2
  linarith

-- The inverse of a small nonzero complex number is large.
private theorem two_lt_norm_inv {t : ℂ} (h0 : t ≠ 0) (h : ‖t‖ < 1 / 2) : 2 < ‖t⁻¹‖ := by
  rw [norm_inv]
  exact (lt_inv_comm₀ (by norm_num) (norm_pos_iff.mpr h0)).mpr (by linarith)

-- `e^{2πiz/48} → 0` at the cusp.
private theorem tendsto_cexp_div_48 :
    Tendsto (fun z : ℂ => cexp (2 * π * I * z / 48)) (comap Complex.im atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : ∀ z : ℂ, ‖cexp (2 * π * I * z / 48)‖ = Real.exp (-(π / 24) * z.im) := by
    intro z
    rw [Complex.norm_exp]
    congr 1
    simp
    ring
  simp_rw [h]
  exact Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_comap)

-- The candidate for `𝔣(41 z)²` built from the cusp branch `b`.
private def cuspW (b : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((weberF z ^ 2)⁻¹ ^ 41 * b (weberF z ^ 2)⁻¹)⁻¹

-- The modular equation near the cusp: `P(𝔣(z)², 𝔣(41 z)²) = 0` for `Im z > Y`.
private theorem P41_weberF_sq_near_cusp : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ z : ℂ, Y < z.im →
    P41 (weberF z ^ 2) (weberF (41 * z) ^ 2) = 0 := by
  obtain ⟨r, hr, b, hb, hb0, hbne, hPb, hPvb⟩ := exists_cusp_branch
  -- Shrink the disc so that `b ≈ 1` and `41 b + s b' ≠ 0` on it.
  have h0r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hbc : ContinuousAt b 0 := (hb 0 h0r).continuousAt
  have hdc : ContinuousAt (fun t => 41 * b t + t * deriv b t) 0 :=
    (continuousAt_const.mul hbc).add (continuousAt_id.mul (hb.deriv 0 h0r).continuousAt)
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ Metric.ball (0 : ℂ) r ∧ ‖b t - 1‖ < 1 / 2 ∧
      41 * b t + t * deriv b t ≠ 0 := by
    refine (show ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ Metric.ball (0 : ℂ) r from
      Metric.ball_mem_nhds 0 hr).and ((?_ : ∀ᶠ t in 𝓝 (0 : ℂ), ‖b t - 1‖ < 1 / 2).and ?_)
    · have := hbc.eventually (Metric.ball_mem_nhds (b 0) (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [this] with t ht
      rw [hb0] at ht
      simpa [dist_eq_norm] using ht
    · exact hdc.eventually_ne (by simp [hb0])
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hρ' : 0 < min ρ (1 / 2) := lt_min hρ (by norm_num)
  -- `s(z) = 1/𝔣(z)² → 0` at the cusp.
  have hs_eq : ∀ z : ℂ, (weberF z ^ 2)⁻¹ =
      ((weberF z * cexp (2 * π * I * z / 48)) ^ 2)⁻¹ * cexp (2 * π * I * z / 48) ^ 2 := by
    intro z
    rw [mul_pow, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)),
      mul_one]
  have hs_lim : Tendsto (fun z : ℂ => (weberF z ^ 2)⁻¹) (comap Complex.im atTop) (𝓝 0) := by
    simp_rw [hs_eq]
    simpa using ((tendsto_weberF_mul.pow 2).inv₀ (by norm_num)).mul (tendsto_cexp_div_48.pow 2)
  -- Choose the half-plane.
  have hall : ∀ᶠ z in comap Complex.im atTop, 0 < z.im ∧ E4c z ≠ 0 ∧ E6c z ≠ 0 ∧
      kleinJ z ≠ 0 ∧ (weberF z ^ 2)⁻¹ ∈ Metric.ball (0 : ℂ) (min ρ (1 / 2)) := by
    have h1 : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
      tendsto_comap.eventually (eventually_gt_atTop 0)
    have h2 : ∀ᶠ z in comap Complex.im atTop, E4c z ≠ 0 := tendsto_E4c.eventually_ne one_ne_zero
    have h3 : ∀ᶠ z in comap Complex.im atTop, E6c z ≠ 0 := tendsto_E6c.eventually_ne one_ne_zero
    have h4 : ∀ᶠ z in comap Complex.im atTop, kleinJ z ≠ 0 :=
      (tendsto_kleinJ_mul_q.eventually_ne one_ne_zero).mono fun z h hj =>
        h (by rw [hj, zero_mul])
    have h5 : ∀ᶠ z in comap Complex.im atTop,
        (weberF z ^ 2)⁻¹ ∈ Metric.ball (0 : ℂ) (min ρ (1 / 2)) :=
      hs_lim.eventually (Metric.ball_mem_nhds 0 hρ')
    exact h1.and (h2.and (h3.and (h4.and h5)))
  obtain ⟨a, -, ha⟩ := (atTop_basis.comap Complex.im).eventually_iff.mp hall
  set Y := max a 0 with hYdef
  set U : Set ℂ := {z | Y < z.im} with hUdef
  have hfact : ∀ z ∈ U, 0 < z.im ∧ E4c z ≠ 0 ∧ E6c z ≠ 0 ∧ kleinJ z ≠ 0 ∧
      (weberF z ^ 2)⁻¹ ∈ Metric.ball (0 : ℂ) (min ρ (1 / 2)) := fun z hz =>
    ha (show z.im ∈ Set.Ici a from le_of_lt (lt_of_le_of_lt (le_max_left a 0) hz))
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  -- Pointwise facts on `U`.
  set A : ℂ → ℂ := fun w => weberF w ^ 2 with hAdef
  have hAd : ∀ z, 0 < z.im → DifferentiableAt ℂ A z := fun z hz =>
    (differentiableOn_weberF.differentiableAt (isOpen_upperSet.mem_nhds hz)).pow 2
  have hA0 : ∀ z, 0 < z.im → A z ≠ 0 := fun z hz => pow_ne_zero _ (weberF_ne_zero hz)
  have hball : ∀ z ∈ U, (A z)⁻¹ ∈ Metric.ball (0 : ℂ) r ∧ ‖b (A z)⁻¹ - 1‖ < 1 / 2 ∧
      41 * b (A z)⁻¹ + (A z)⁻¹ * deriv b (A z)⁻¹ ≠ 0 ∧ ‖(A z)⁻¹‖ < 1 / 2 := by
    intro z hz
    have h5 := (hfact z hz).2.2.2.2
    obtain ⟨h1, h2, h3⟩ := hρs _ (Metric.ball_subset_ball (min_le_left _ _) h5)
    exact ⟨h1, h2, h3, lt_of_lt_of_le (mem_ball_zero_iff.mp h5) (min_le_right _ _)⟩
  have hAd' : ∀ z ∈ U, deriv A z ≠ 0 := by
    intro z hz
    obtain ⟨hzim, h4, h6, hj, -⟩ := hfact z hz
    have hRd : DifferentiableAt ℂ weberR (A z) := by
      change DifferentiableAt ℂ (fun w => (w ^ 12 - 16) ^ 3 / w ^ 12) (A z)
      exact (((differentiableAt_id.pow 12).sub_const 16).pow 3).div (differentiableAt_id.pow 12)
        (pow_ne_zero _ (hA0 z hzim))
    have heq : kleinJ =ᶠ[𝓝 z] weberR ∘ A := by
      filter_upwards [isOpen_upperSet.mem_nhds hzim] with w hw
      exact kleinJ_eq_weberR hw
    have hjd : deriv kleinJ z = deriv weberR (A z) * deriv A z := by
      rw [heq.deriv_eq, deriv_comp z hRd (hAd z hzim)]
    intro h0
    have hk := (hasDerivAt_kleinJ hzim h4).deriv
    rw [hjd, h0, mul_zero] at hk
    have hne : -2 * π * I * kleinJ z * E6c z / E4c z ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hj) h6) h4
    exact hne hk.symm
  -- The derivative of `W`.
  have hWd : ∀ z ∈ U, HasDerivAt (cuspW b)
      ((-((A z)⁻¹ ^ 40 * (41 * b (A z)⁻¹ + (A z)⁻¹ * deriv b (A z)⁻¹)) /
        ((A z)⁻¹ ^ 41 * b (A z)⁻¹) ^ 2) * (-deriv A z / A z ^ 2)) z := by
    intro z hz
    obtain ⟨hzim, -⟩ := hfact z hz
    obtain ⟨hbr, -, -, -⟩ := hball z hz
    set t := (A z)⁻¹ with ht
    have ht0 : t ≠ 0 := inv_ne_zero (hA0 z hzim)
    have hbd : DifferentiableAt ℂ b t :=
      (hb t hbr).differentiableAt
    have hg1 : HasDerivAt (fun x => x ^ 41 * b x) (t ^ 40 * (41 * b t + t * deriv b t)) t := by
      have := (hasDerivAt_pow 41 t).mul hbd.hasDerivAt
      convert this using 1
      norm_num
      ring
    have hg : HasDerivAt (fun x => (x ^ 41 * b x)⁻¹)
        (-(t ^ 40 * (41 * b t + t * deriv b t)) / (t ^ 41 * b t) ^ 2) t :=
      hg1.inv (mul_ne_zero (pow_ne_zero _ ht0) (hbne t hbr))
    have hs : HasDerivAt (fun w => (A w)⁻¹) (-deriv A z / A z ^ 2) z :=
      (hAd z hzim).hasDerivAt.inv (hA0 z hzim)
    have hc := hg.comp z hs
    exact hc
  have hW' : ∀ z ∈ U, deriv (cuspW b) z ≠ 0 := by
    intro z hz
    obtain ⟨hzim, -⟩ := hfact z hz
    obtain ⟨hbr, -, hd, -⟩ := hball z hz
    have ht0 : (A z)⁻¹ ≠ 0 := inv_ne_zero (hA0 z hzim)
    rw [(hWd z hz).deriv]
    refine mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ht0) hd))
      (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ht0) (hbne _ hbr))))
      (div_ne_zero (neg_ne_zero.mpr (hAd' z hz)) (pow_ne_zero _ (hA0 z hzim)))
  have hAU : DifferentiableOn ℂ A U := fun z hz =>
    (hAd z (hfact z hz).1).differentiableWithinAt
  have hWU : DifferentiableOn ℂ (cuspW b) U := fun z hz =>
    (hWd z hz).differentiableAt.differentiableWithinAt
  have hPU : ∀ z ∈ U, P41 (A z) (cuspW b z) = 0 := by
    intro z hz
    obtain ⟨hzim, -⟩ := hfact z hz
    obtain ⟨hbr, -⟩ := hball z hz
    have := hPb _ hbr (inv_ne_zero (hA0 z hzim))
    simp only [inv_inv] at this
    exact this
  have hPvU : ∀ z ∈ U, P41v (A z) (cuspW b z) ≠ 0 := by
    intro z hz
    obtain ⟨hzim, -⟩ := hfact z hz
    obtain ⟨hbr, -⟩ := hball z hz
    have := hPvb _ hbr (inv_ne_zero (hA0 z hzim))
    simp only [inv_inv] at this
    exact this
  have hA0U : ∀ z ∈ U, A z ≠ 0 ∧ A z ^ 12 ≠ 64 := by
    intro z hz
    obtain ⟨hzim, -⟩ := hfact z hz
    obtain ⟨-, -, -, hsm⟩ := hball z hz
    refine ⟨hA0 z hzim, pow_twelve_ne_of_two_lt ?_⟩
    have := two_lt_norm_inv (inv_ne_zero (hA0 z hzim)) hsm
    rwa [inv_inv] at this
  have hW0U : ∀ z ∈ U, cuspW b z ≠ 0 ∧ cuspW b z ^ 12 ≠ 64 := by
    intro z hz
    obtain ⟨hzim, -⟩ := hfact z hz
    obtain ⟨hbr, hb1, -, hsm⟩ := hball z hz
    have ht0 : (A z)⁻¹ ≠ 0 := inv_ne_zero (hA0 z hzim)
    have hm0 : (A z)⁻¹ ^ 41 * b (A z)⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ ht0) (hbne _ hbr)
    refine ⟨inv_ne_zero hm0, pow_twelve_ne_of_two_lt (two_lt_norm_inv hm0 ?_)⟩
    have hbn : ‖b (A z)⁻¹‖ < 3 / 2 := by
      have := norm_sub_norm_le (b (A z)⁻¹) 1
      rw [norm_one] at this
      linarith
    have hn0 : 0 ≤ ‖(A z)⁻¹‖ := norm_nonneg _
    have hp : ‖(A z)⁻¹‖ ^ 41 ≤ ‖(A z)⁻¹‖ ^ 2 :=
      pow_le_pow_of_le_one hn0 (by linarith) (by norm_num)
    have hp2 : ‖(A z)⁻¹‖ ^ 2 < 1 / 4 := by nlinarith
    rw [norm_mul, norm_pow]
    calc ‖(A z)⁻¹‖ ^ 41 * ‖b (A z)⁻¹‖ ≤ ‖(A z)⁻¹‖ ^ 2 * (3 / 2) :=
          mul_le_mul hp hbn.le (norm_nonneg _) (by positivity)
      _ < 1 / 2 := by nlinarith
  -- Transport of the Schwarzian equation.
  have hT := invariant_transport hUo hAU hWU hPU hPvU hAd' hW' hA0U hW0U
  have hS : ∀ z ∈ U, invariantIt (cuspW b z) * deriv (cuspW b) z ^ 2 +
      schwarzian (cuspW b) z = 0 := by
    intro z hz
    obtain ⟨hzim, h4, h6, -⟩ := hfact z hz
    have h1 := hT z hz
    have h2 := schwarzian_weberF_sq hzim h4 h6
    linear_combination h2 - h1
  -- The cusp behaviour of `W`.
  have hW_eq : ∀ z : ℂ, cuspW b z * cexp (2 * π * I * (41 * z) / 24) =
      ((weberF z * cexp (2 * π * I * z / 48)) ^ 2) ^ 41 * (b (weberF z ^ 2)⁻¹)⁻¹ := by
    intro z
    have he : cexp (2 * π * I * (41 * z) / 24) = cexp (2 * π * I * z / 48) ^ 82 := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [he, cuspW, mul_inv, ← inv_pow, inv_inv]
    ring
  have hcusp : Tendsto (fun z => cuspW b z * cexp (2 * π * I * (41 * z) / 24))
      (comap Complex.im atTop ⊓ 𝓟 U) (𝓝 1) := by
    refine Tendsto.mono_left ?_ inf_le_left
    simp_rw [hW_eq]
    have hb1 : Tendsto (fun z : ℂ => b (weberF z ^ 2)⁻¹) (comap Complex.im atTop) (𝓝 1) := by
      rw [← hb0]
      exact hbc.tendsto.comp hs_lim
    simpa using ((tendsto_weberF_mul.pow 2).pow 41).mul (hb1.inv₀ one_ne_zero)
  have hUH : U ⊆ upperSet := fun z hz =>
    lt_of_le_of_lt (le_max_right a 0) (show Y < z.im from hz)
  have hunb : ∀ y : ℝ, ∃ z ∈ U, y < z.im := by
    intro y
    refine ⟨((max y Y + 1 : ℝ) : ℂ) * I, ?_, ?_⟩
    · change Y < (((max y Y + 1 : ℝ) : ℂ) * I).im
      simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero, mul_one]
      linarith [le_max_right y Y]
    · simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero, mul_one]
      linarith [le_max_left y Y]
  have hid := eqOn_weberF_sq_forty_one hUo (convex_halfSpace_im_gt Y) hUH hunb hWU hW' hS hcusp
  refine ⟨Y, le_max_right a 0, fun z hz => ?_⟩
  rw [← hid z hz]
  exact hPU z hz

/-- **Guillera's degree-41 modular equation.** For $z$ in the upper half-plane,
$P(\mathfrak f(z)^2, \mathfrak f(41 z)^2) = 0$. -/
theorem P41_weberF_sq {z : ℂ} (hz : 0 < z.im) : P41 (weberF z ^ 2) (weberF (41 * z) ^ 2) = 0 := by
  obtain ⟨Y, hY0, hY⟩ := P41_weberF_sq_near_cusp
  have hmap : Set.MapsTo (fun w : ℂ => 41 * w) upperSet upperSet := fun w hw => by
    change 0 < (41 * w).im
    simpa using (show (0 : ℝ) < w.im from hw)
  have hd : DifferentiableOn ℂ (fun w => P41 (weberF w ^ 2) (weberF (41 * w) ^ 2)) upperSet :=
    differentiableOn_evalM Pmonos (differentiableOn_weberF.pow 2)
      ((differentiableOn_weberF.comp ((differentiableOn_const _).mul differentiableOn_id)
        hmap).pow 2)
  have hpc : IsPreconnected upperSet := (convex_halfSpace_im_gt 0).isPreconnected
  have hz0 : ((Y + 1 : ℝ) : ℂ) * I ∈ upperSet := by
    change 0 < (((Y + 1 : ℝ) : ℂ) * I).im
    simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero, mul_one]
    linarith
  have hev : (fun w => P41 (weberF w ^ 2) (weberF (41 * w) ^ 2)) =ᶠ[𝓝 (((Y + 1 : ℝ) : ℂ) * I)]
      0 := by
    have hY1 : Y < (((Y + 1 : ℝ) : ℂ) * I).im := by
      simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero, mul_one]
      linarith
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hY1] with w hw
    exact hY w hw
  exact (hd.analyticOnNhd isOpen_upperSet).eqOn_zero_of_preconnected_of_eventuallyEq_zero hpc
    hz0 hev hz

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
