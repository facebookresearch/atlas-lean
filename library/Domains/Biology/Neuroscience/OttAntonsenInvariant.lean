/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.OttAntonsenAnsatz
public import Domains.Biology.Neuroscience.OttAntonsenOrder
public import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Invariance of the Ott–Antonsen Lorentzian manifold

The pole dynamics close on the order parameter. For a prescribed mean-field forcing, we
control frequency dependence using the exact linear equation for differences of two Riccati
trajectories. Below the real axis, the frequency term damps the initial data and the bounded
forcing. For evaluation at the Lorentzian pole we subtract the value at that pole to cancel
the singularity before applying the Cauchy–Goursat theorem.

## References

* [E. Ott and T. M. Antonsen, *Low dimensional behavior of large systems of globally
  coupled oscillators* (§III, Eqs. (6)–(9) and the pole calculation;
  §IV.b, Eqs. (13)–(14))][ottantonsen2008oa].
* The preservation proof for the strict-real-boundary subclass, the complex frequency
  dependence and uniqueness at the pole with one-sided derivatives are derived here.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.OttAntonsenWanted

open Complex Filter Metric Set Topology MeasureTheory ProbabilityTheory
open scoped NNReal Interval
local notation "conj" => starRingEnd ℂ
open MathlibExt.Analysis.ODE.MaximalSolutionWanted (ode_maximal_solution_exit_compact)
open Domains.Biology.Neuroscience.OttAntonsenAnsatz
  (ansatzField_eq_damping_add ansatz_norm_lt_one_on_Icc exists_unique_ansatz_solution)

/-- The strict-real-boundary subclass of the functions on Ott and Antonsen's invariant manifold
(Section III): bounded by `1` and continuous on the closed lower half-plane, holomorphic on the
open lower half-plane, of modulus `< 1` on the real axis, and tending to `0` as `Im w → -∞`,
uniformly in `Re w`. The manifold itself asks only `|α(ω, t)| ≤ 1` for real `ω`: their example
`k e^{-iωc}` with `k = c = 1` is holomorphic, tends to `0` as `Im ω → -∞` and has modulus `1` on
the real axis, so it lies on the manifold but not in this subclass. -/
structure Admissible (β : ℂ → ℂ) : Prop where
  norm_le_one : ∀ w : ℂ, w.im ≤ 0 → ‖β w‖ ≤ 1
  continuousOn : ContinuousOn β {w | w.im ≤ 0}
  differentiableOn : DifferentiableOn ℂ β {w | w.im < 0}
  norm_lt_one_real : ∀ x : ℝ, ‖β x‖ < 1
  tendsto_zero : Tendsto β (comap im atBot ⊓ 𝓟 {w | w.im ≤ 0}) (𝓝 0)


private theorem lower_open : IsOpen {z : ℂ | z.im < 0} :=
  isOpen_lt continuous_im continuous_const

private theorem lower_convex : Convex ℝ {z : ℂ | z.im < 0} := by
  intro x hx y hy a b ha hb hab
  change (a • x + b • y).im < 0
  simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  change x.im < 0 at hx
  change y.im < 0 at hy
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_add]
    exact mul_neg_of_pos_of_neg (by linarith) hy
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hx)
      (mul_nonpos_of_nonneg_of_nonpos hb hy.le)

private theorem norm_lt_one_lower {f : ℂ → ℂ} (hf : Admissible f) {z : ℂ} (hz : z.im ≤ 0) :
    ‖f z‖ < 1 := by
  rcases hz.eq_or_lt with he | hs
  · have hez : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [he])
    rw [← hez]
    exact hf.norm_lt_one_real z.re
  by_contra! hn
  have hz' : ‖f z‖ = 1 := le_antisymm (hf.norm_le_one z hs.le) hn
  have hcl : closure {z : ℂ | z.im < 0} ⊆ {z : ℂ | z.im ≤ 0} :=
    closure_minimal (fun w hw => (show w.im < 0 from hw).le)
      (isClosed_le continuous_im continuous_const)
  have hm := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn lower_convex.isPreconnected
    lower_open (f := f) (c := z) ⟨hf.differentiableOn, hf.continuousOn.mono hcl⟩ hs
    (show IsMaxOn (norm ∘ f) {z : ℂ | z.im < 0} z from fun w hw => by
      change ‖f w‖ ≤ ‖f z‖
      rw [hz']
      exact hf.norm_le_one w (show w.im < 0 from hw).le)
  have hzero : (0 : ℂ) ∈ closure {z : ℂ | z.im < 0} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((-ε / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
    · change (((-ε / 2 : ℝ) : ℂ) * I).im < 0
      simp only [mul_im, ofReal_re, ofReal_im, I_im, I_re, mul_one, zero_mul, add_zero]
      linarith
    · rw [dist_zero_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      linarith
  have hnorm : ‖f 0‖ = ‖f z‖ := hm hzero
  rw [hz'] at hnorm
  exact (ne_of_lt (hf.norm_lt_one_real 0)) (by simpa using hnorm)

private theorem conj_orderField (K Λ Ω ω₀ : ℝ) (z : ℂ) :
    conj (orderField K Λ Ω ω₀ z) = ansatzField Ω (ω₀ - I) (K * z + Λ) (conj z) := by
  rw [orderField, ansatzField_eq_damping_add]
  simp only [map_sub, map_mul, map_add, map_neg, map_div₀, map_pow, map_one, map_ofNat,
    conj_ofReal, conj_conj, conj_I, sub_im, ofReal_im, I_im, zero_sub, ofReal_neg, ofReal_one,
    sub_re, ofReal_re, I_re, sub_zero, ofReal_sub]
  ring

private theorem conj_hasDerivAt {u : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt u v t) :
    HasDerivAt (fun s => conj (u s)) (conj v) t := by
  have h' := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp t h.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun s => conj (u s)) (conj ((1 : ℝ) • v)) t at h'
  simpa only [one_smul] using! h'

private theorem orderField_contDiff (K Λ Ω ω₀ : ℝ) : ContDiff ℝ 1 (orderField K Λ Ω ω₀) := by
  have hc : ContDiff ℝ 1 (conj : ℂ → ℂ) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff
  have hd : ContDiff ℝ 1 (fun z : ℂ => (K : ℂ) * z + Λ) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  unfold orderField
  exact (contDiff_const.mul (((hc.comp hd).mul (contDiff_id.pow 2)).sub hd)).sub
    (contDiff_const.mul contDiff_id)

private theorem exists_order_solution (K Λ Ω ω₀ : ℝ) (z₀ : ℂ) (h₀ : ‖z₀‖ < 1) :
    ∃ r : ℝ → ℂ, Continuous r ∧ r 0 = z₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt r (orderField K Λ Ω ω₀ (r t)) (Ici 0) t) ∧
      ∀ t ≥ 0, ‖r t‖ < 1 := by
  let f := orderField K Λ Ω ω₀
  have hf : ContDiff ℝ 1 f := orderField_contDiff K Λ Ω ω₀
  obtain ⟨J, r, hr₀, _, hJ₀, hJint, hsol, hexit⟩ :=
    ode_maximal_solution_exit_compact univ (fun p : ℝ × ℂ => f p.2) 0 z₀ isOpen_univ
      (mem_univ _) (hf.continuous.comp continuous_snd).continuousOn (by
        intro p _
        have hd : DifferentiableAt ℝ f p.2 := hf.differentiable (by norm_num) _
        have hstrict := hf.contDiffAt.hasStrictFDerivAt hd.hasFDerivAt (by norm_num)
        obtain ⟨C, s, hs, hL⟩ := hstrict.exists_lipschitzOnWith
        refine ⟨C, univ ×ˢ s, prod_mem_nhds univ_mem hs, ?_⟩
        intro t x y hx hy
        exact hL.dist_le_mul x hx.1.2 y hy.1.2)
  have hn (t : ℝ) (ht : 0 ≤ t) (htJ : t ∈ J) : ‖r t‖ < 1 := by
    let F (s : ℝ) : ℂ := K * r s + Λ
    have hc : ContinuousOn r (Icc 0 t) := fun s hs =>
      (hsol s (hJint 0 hJ₀ t htJ hs)).2.continuousAt.continuousWithinAt
    have hF : ContinuousOn F (Icc 0 t) := (continuousOn_const.mul hc).add continuousOn_const
    have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivAt (fun v => conj (r v))
          (ansatzField Ω (ω₀ - I) (F s) (conj (r s))) s := by
      rw [← conj_orderField]
      exact conj_hasDerivAt (hsol s (hJint 0 hJ₀ t htJ hs)).2
    simpa only [norm_conj] using ansatz_norm_lt_one_on_Icc Ω (ω₀ - I)
      (by simp) hF ht (by simpa [hr₀] using h₀) hd
  have hall (t : ℝ) (ht : 0 ≤ t) : t ∈ J := by
    by_contra hnot
    have hub (s : ℝ) (hs : s ∈ J) : s ≤ t := by
      by_contra! hlt
      exact hnot (hJint 0 hJ₀ s hs ⟨ht, hlt.le⟩)
    obtain ⟨c, hc, hout⟩ := (hexit (Icc 0 t ×ˢ closedBall 0 1)
      (isCompact_Icc.prod (isCompact_closedBall _ _)) (subset_univ _)).1
    have hm : max 0 c ∈ J := by
      rcases le_total 0 c with hc' | hc'
      · rwa [max_eq_right hc']
      · rwa [max_eq_left hc']
    exact hout _ hm (le_max_right _ _)
      ⟨⟨le_max_left _ _, hub _ hm⟩, mem_closedBall_zero_iff.mpr (hn _ (le_max_left _ _) hm).le⟩
  let R (t : ℝ) := r (max 0 t)
  have hR (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : R t = r t := by simp [R, max_eq_right ht]
  refine ⟨R, ?_, by simpa [R] using hr₀, ?_, fun t ht => hR t ht ▸ hn t ht (hall t ht)⟩
  · exact (show ContinuousOn r (Ici 0) from fun t ht =>
      (hsol t (hall t ht)).2.continuousAt.continuousWithinAt).comp_continuous
      (continuous_const.max continuous_id) (fun _ => le_max_left _ _)
  · intro t ht
    rw [hR t ht]
    exact (hsol t (hall t ht)).2.hasDerivWithinAt.congr hR (hR t ht)

section Lorentzian

private theorem integral_lorentzian_one (c : ℝ) {β : ℂ → ℂ} (hβ : Admissible β) :
    ∫ x : ℝ, β x * (cauchyPDFReal c 1 x : ℂ) = β (c - I) := by
  classical
  let p : ℂ := (c : ℂ) - I
  let q : ℂ := (c : ℂ) + I
  let d : ℂ → ℂ := Function.update (fun z => (β z - β p) / (z - p)) p (deriv β p)
  let H : ℂ → ℂ := fun z => d z / (z - q)
  let lo : Set ℂ := {z | z.im ≤ 0}
  have hp : p.im < 0 := by simp [p]
  have hq (z : ℂ) (hz : z ∈ lo) : z - q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    change z.im ≤ 0 at hz
    rw [he] at hz
    norm_num [q] at hz
  have hnorm_center (r : ℂ) (hr : r = p ∨ r = q) : ‖r - (c : ℂ)‖ = 1 := by
    rcases hr with rfl | rfl
    · rw [show p - (c : ℂ) = -I by dsimp [p]; ring, norm_neg, norm_I]
    · rw [show q - (c : ℂ) = I by dsimp [q]; ring, norm_I]
  have hd_p : ContinuousAt d p :=
    ((hβ.differentiableOn.differentiableAt (lower_open.mem_nhds hp)).hasDerivAt).continuousAt_div
  have hNear (z : ℂ) (hz : z ≠ p) :
      H =ᶠ[𝓝 z] fun w => (β w - β p) / ((w - p) * (w - q)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp only [H, d, Function.update_of_ne hw, div_div]
  have hcH : ContinuousOn H lo := by
    intro z hz
    by_cases he : z = p
    · subst z
      exact (hd_p.div (continuousAt_id.sub continuousAt_const) (hq _ hz)).continuousWithinAt
    · have hc : ContinuousWithinAt (fun w => (β w - β p) / ((w - p) * (w - q))) lo z :=
        ((hβ.continuousOn z hz).sub continuousWithinAt_const).div
        ((continuousWithinAt_id.sub continuousWithinAt_const).mul
          (continuousWithinAt_id.sub continuousWithinAt_const))
        (mul_ne_zero (sub_ne_zero.mpr he) (hq _ hz))
      exact hc.congr_of_eventuallyEq ((hNear z he).filter_mono nhdsWithin_le_nhds)
        (hNear z he).eq_of_nhds
  have hdH (z : ℂ) (hz : z.im < 0) (hne : z ≠ p) : DifferentiableAt ℂ H z := by
    have hD := (hβ.differentiableOn.differentiableAt (lower_open.mem_nhds hz)).sub_const (β p)
    have hden : DifferentiableAt ℂ (fun w : ℂ => (w - p) * (w - q)) z := by fun_prop
    have he : DifferentiableAt ℂ (fun w => (β w - β p) / ((w - p) * (w - q))) z :=
      hD.div hden (mul_ne_zero (sub_ne_zero.mpr hne) (hq _ hz.le))
    exact he.congr_of_eventuallyEq (hNear z hne)
  have hreal (x : ℝ) : H x = (Real.pi : ℂ) * ((β x - β p) * (cauchyPDFReal c 1 x : ℂ)) := by
    have hxp : (x : ℂ) ≠ p := by
      intro he
      have := congrArg Complex.im he
      simp [p] at this
    have hmul : ((x : ℂ) - p) * ((x : ℂ) - q) = (((x - c) ^ 2 + 1 : ℝ) : ℂ) := by
      push_cast
      dsimp [p, q]
      linear_combination -I_mul_I
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp only [H, d]
    rw [Function.update_of_ne hxp, div_div, hmul, cauchyPDFReal_def]
    push_cast
    rw [one_pow, mul_one, div_eq_mul_inv]
    calc
      _ = (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ * ((β x - β p) * (((x : ℂ) - c)^2 + 1)⁻¹) := by
        rw [mul_inv_cancel₀ hpi, one_mul]
      _ = _ := by ring
  have hbound (R : ℝ) (hR : 2 ≤ R) (z : ℂ) (hz : z ∈ lo) (hzR : R ≤ ‖z - (c : ℂ)‖) :
      ‖H z‖ ≤ 8 / R ^ 2 := by
    have hr (w : ℂ) (hw : w = p ∨ w = q) : R / 2 ≤ ‖z - w‖ := by
      have hh := norm_add_le (z - w) (w - (c : ℂ))
      rw [sub_add_sub_cancel, hnorm_center _ hw] at hh
      linarith
    have hzp : z ≠ p := by
      intro he
      have hh := hr p (Or.inl rfl)
      simp [he] at hh
      linarith
    dsimp only [H, d]
    rw [Function.update_of_ne hzp, div_div, norm_div, norm_mul]
    have hnum : ‖β z - β p‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hβ.norm_le_one z hz, hβ.norm_le_one p hp.le])
    have hRpos : 0 < R := by linarith
    have hpn := hr p (Or.inl rfl)
    have hqn := hr q (Or.inr rfl)
    calc
      _ ≤ 2 / ((R / 2) * (R / 2)) := by gcongr
      _ = 8 / R ^ 2 := by ring
  let A (R : ℝ) := ∫ x : ℝ in c - R..c + R, H x
  have hA (R : ℝ) (hR : 2 ≤ R) : ‖A R‖ ≤ 32 / R := by
    have hr : 0 ≤ R := by linarith
    have hle : c - R ≤ c + R := by linarith
    let z : ℂ := (c - R : ℝ) - (R : ℂ) * I
    let w : ℂ := c + R
    have hzre : z.re = c - R := by simp [z, mul_re]
    have hzim : z.im = -R := by simp [z, mul_im]
    have hwre : w.re = c + R := by simp [w]
    have hwim : w.im = 0 := by simp [w]
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      H z w {p} (countable_singleton p) (hcH.mono (by
        intro u hu
        rw [mem_reProdIm, hzim, hwim, uIcc_of_le (neg_nonpos.mpr hr)] at hu
        exact hu.2.2)) (by
          intro u hu
          have h := hu.1
          rw [mem_reProdIm, hzim, hwim, max_eq_right (neg_nonpos.mpr hr)] at h
          exact hdH u h.2.2 hu.2)
    simp only [hzre, hzim, hwre, hwim, ofReal_zero, zero_mul, add_zero] at hrect
    let B := ∫ x : ℝ in c - R..c + R, H (x + (-R : ℝ) * I)
    let L := ∫ y : ℝ in -R..0, H ((c - R : ℝ) + y * I)
    let U := ∫ y : ℝ in -R..0, H ((c + R : ℝ) + y * I)
    have hBL : ‖B‖ ≤ 8 / R ^ 2 * (2 * R) := by
      have hb (x : ℝ) : ‖H ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ 8 / R ^ 2 := by
        apply hbound R hR
        · simp [lo, mul_im, hr]
        · simpa [sub_im, mul_im, abs_neg, abs_of_nonneg hr] using
            abs_im_le_norm ((x : ℂ) + ((-R : ℝ) : ℂ) * I - (c : ℂ))
      calc
        _ ≤ 8 / R ^ 2 * |c + R - (c - R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hb x)
        _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    have hVL (x : ℝ) (hx : |x - c| = R) :
        ‖∫ y : ℝ in -R..0, H (x + y * I)‖ ≤ 8 / R ^ 2 * R := by
      have hv (y : ℝ) (hy : y ∈ Ι (-R) 0) : ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤ 8 / R ^ 2 := by
        rw [uIoc_of_le (neg_nonpos.mpr hr)] at hy
        apply hbound R hR
        · simpa [lo, mul_im] using hy.2
        · simpa [sub_re, mul_re, hx] using abs_re_le_norm ((x : ℂ) + (y : ℂ) * I - (c : ℂ))
      simpa [abs_of_nonneg hr] using intervalIntegral.norm_integral_le_of_norm_le_const hv
    have hbL : ‖L‖ ≤ 8 / R ^ 2 * R := hVL (c - R) (by rw [sub_right_comm, sub_self, zero_sub,
      abs_neg, abs_of_nonneg hr])
    have hbU : ‖U‖ ≤ 8 / R ^ 2 * R := hVL (c + R) (by rw [add_sub_cancel_left, abs_of_nonneg hr])
    have he : B - A R + I • U - I • L = 0 := hrect
    have he' : A R = B + I • U - I • L := by linear_combination -he
    rw [he']
    calc
      _ ≤ ‖B + I • U‖ + ‖I • L‖ := norm_sub_le _ _
      _ ≤ (‖B‖ + ‖I • U‖) + ‖I • L‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ 8 / R ^ 2 * (2 * R) + 8 / R ^ 2 * R + 8 / R ^ 2 * R := by
        simp only [norm_smul, norm_I, one_mul]
        exact add_le_add (add_le_add hBL hbU) hbL
      _ = _ := by field_simp; ring
  have hβR : Continuous (fun x : ℝ => β (x : ℂ)) :=
    hβ.continuousOn.comp_continuous continuous_ofReal (fun _ => by simp)
  have hpdf : Integrable (cauchyPDFReal c 1) := integrable_cauchyPDFReal c
  have hpdfC : Integrable (fun x : ℝ => (cauchyPDFReal c 1 x : ℂ)) := hpdf.ofReal
  have hf : Integrable (fun x : ℝ => β (x : ℂ) * (cauchyPDFReal c 1 x : ℂ)) := by
    apply hpdf.mono' (hβR.stronglyMeasurable.aestronglyMeasurable.mul hpdfC.aestronglyMeasurable)
    filter_upwards with x
    have hx := (cauchyPDF_pos c (by norm_num : (1 : ℝ≥0) ≠ 0) x).le
    change ‖β (x : ℂ) * (cauchyPDFReal c 1 x : ℂ)‖ ≤ cauchyPDFReal c 1 x
    rw [norm_mul, norm_real, Real.norm_of_nonneg hx]
    exact mul_le_of_le_one_left hx (hβ.norm_le_one x (by simp))
  have hg : Integrable (fun x : ℝ => β p * (cauchyPDFReal c 1 x : ℂ)) := hpdfC.const_mul _
  have hH : Integrable (fun x : ℝ => H (x : ℂ)) := by
    simp_rw [hreal, sub_mul]
    exact (hf.sub hg).const_mul _
  have hlimit : Tendsto A atTop (𝓝 (∫ x : ℝ, H (x : ℂ))) :=
    intervalIntegral_tendsto_integral hH (a := fun R : ℝ => c - R) (b := fun R : ℝ => c + R)
      (by
        simp only [sub_eq_add_neg]
        exact tendsto_atBot_add_const_left _ c tendsto_neg_atTop_atBot)
      (tendsto_atTop_add_const_left _ c tendsto_id)
  have hz : Tendsto A atTop (𝓝 0) := by
    exact squeeze_zero_norm' ((eventually_ge_atTop 2).mono fun R hR => hA R hR)
      (tendsto_const_nhds.div_atTop tendsto_id)
  have he := tendsto_nhds_unique hlimit hz
  simp_rw [hreal, sub_mul] at he
  have hmass : (∫ x : ℝ, (cauchyPDFReal c 1 x : ℂ)) = 1 := by
    have h := Complex.ofRealCLM.integral_comp_comm hpdf
    change (∫ x : ℝ, (cauchyPDFReal c 1 x : ℂ)) = ((∫ x, cauchyPDFReal c 1 x : ℝ) : ℂ) at h
    rw [integral_cauchyPDFReal_eq_one c (by norm_num), ofReal_one] at h
    exact h
  rw [integral_const_mul, integral_sub hf hg, integral_const_mul, hmass, mul_one] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (ofReal_ne_zero.mpr Real.pi_ne_zero))

end Lorentzian

section Variation

private theorem primitive_derivative {T : ℝ} {a : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun y => ∫ s in (0 : ℝ)..y, a s) (a t) (Icc 0 T) t := by
  let _ : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
  refine intervalIntegral.integral_hasDerivWithinAt_right ?_ ?_ (ha t ht)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact ha.mono (Icc_subset_Icc_right ht.2)
  · exact ha.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t

private theorem continuousOn_primitive {T : ℝ} {a : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 T)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, a s) (Icc 0 T) :=
  fun _ ht => (primitive_derivative ha ht).continuousWithinAt

private theorem intervalIntegrable_of_continuousOn {a : ℝ → ℂ} {s t T : ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    IntervalIntegrable a volume s t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hst]
  exact ha.mono (Icc_subset_Icc hs ht)

private theorem primitive_sub {T : ℝ} {a : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 T))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ v in (0 : ℝ)..t, a v) - (∫ v in (0 : ℝ)..s, a v) = ∫ v in s..t, a v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn ha le_rfl hs (hst.trans ht))
    (intervalIntegrable_of_continuousOn ha hs hst ht), add_sub_cancel_left]

-- An integrating factor for the complex-valued scalar equation on a real time interval.
private theorem linear_variation {T : ℝ} (hT : 0 ≤ T) {a b u : ℝ → ℂ}
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (a t * u t + b t) (Icc 0 T) t) :
    u T = exp (∫ v in (0 : ℝ)..T, a v) * u 0 +
      ∫ s in (0 : ℝ)..T, exp (∫ v in s..T, a v) * b s := by
  let P (t : ℝ) := ∫ s in (0 : ℝ)..t, a s
  let U (t : ℝ) := exp (-P t) * u t
  have hU (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt U (exp (-P t) * b t) (Icc 0 T) t := by
    have hP : HasDerivWithinAt P (a t) (Icc 0 T) t := primitive_derivative ha ht
    have hemp : HasDerivWithinAt (fun s => exp (-P s)) (exp (-P t) * (-a t)) (Icc 0 T) t :=
      hP.neg.cexp
    dsimp only [U]
    convert hemp.mul (hu t ht) using 1
    ring
  have hcont : ContinuousOn (fun t => exp (-P t) * b t) (Icc 0 T) :=
    (continuous_exp.comp_continuousOn (continuousOn_primitive ha).neg).mul hb
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := U) hT
    (fun t ht => (hU t ht).continuousWithinAt)
    (fun t ht => ((hU t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (intervalIntegrable_of_continuousOn hcont le_rfl hT le_rfl)
  have hU0 : U 0 = u 0 := by simp [U, P]
  have he' : exp (-P T) * u T = u 0 + ∫ t in (0 : ℝ)..T, exp (-P t) * b t := by
    rw [hU0] at he
    linear_combination -he
  calc
    u T = exp (P T) * (exp (-P T) * u T) := by
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = exp (P T) * u 0 + ∫ t in (0 : ℝ)..T, exp (P T) * (exp (-P t) * b t) := by
      rw [he', mul_add, intervalIntegral.integral_const_mul]
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hT] at hs
      change exp (P T) * (exp (-P s) * b s) = exp (∫ v in s..T, a v) * b s
      rw [← mul_assoc, ← Complex.exp_add, ← sub_eq_add_neg]
      exact congrArg (fun x => exp x * b s) (primitive_sub ha hs.1 hs.2 le_rfl)

private theorem freq_difference (Ω : ℝ) {F : ℝ → ℂ} (hF : Continuous F)
    {u : ℂ → ℝ → ℂ} (hu : ∀ w, w.im ≤ 0 → ∀ s ≥ 0,
      HasDerivWithinAt (u w) (ansatzField Ω w (F s) (u w s)) (Ici 0) s)
    {w z : ℂ} (hw : w.im ≤ 0) (hz : z.im ≤ 0) {T : ℝ} (hT : 0 ≤ T) :
    let a := fun s => -I * (w - Ω) - F s * (u w s + u z s) / 2
    u w T - u z T = exp (∫ s in (0 : ℝ)..T, a s) * (u w 0 - u z 0) +
      (-I * (w - z)) * (∫ s in (0 : ℝ)..T, exp (∫ v in s..T, a v) * u z s) := by
  dsimp only
  let a := fun s => -I * (w - Ω) - F s * (u w s + u z s) / 2
  have uc (ζ : ℂ) (hζ : ζ.im ≤ 0) : ContinuousOn (u ζ) (Icc 0 T) :=
    fun s hs => ((hu ζ hζ s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
  have ha : ContinuousOn a (Icc 0 T) := continuousOn_const.sub
    ((hF.continuousOn.mul ((uc w hw).add (uc z hz))).div_const 2)
  have hb : ContinuousOn (fun s => (-I * (w - z)) * u z s) (Icc 0 T) :=
    continuousOn_const.mul (uc z hz)
  have he := linear_variation hT ha hb (u := fun s => u w s - u z s) (by
    intro s hs
    have hh := ((hu w hw s hs.1).sub (hu z hz s hs.1)).mono
      (show Icc (0 : ℝ) T ⊆ Ici 0 from Icc_subset_Ici_self)
    convert hh using 1
    dsimp only [a]
    unfold ansatzField
    ring)
  rw [he, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  ring

private theorem continuousOn_exp_sub_primitive {T : ℝ} {a : ℝ → ℂ}
    (ha : ContinuousOn a (Icc 0 T)) :
    ContinuousOn (fun s => exp (∫ v in s..T, a v)) (Icc 0 T) := by
  have hc : ContinuousOn (fun s => exp ((∫ v in (0 : ℝ)..T, a v) - ∫ v in (0 : ℝ)..s, a v))
      (Icc 0 T) :=
    continuous_exp.comp_continuousOn (continuousOn_const.sub (continuousOn_primitive ha))
  refine hc.congr (fun s hs => ?_)
  exact congrArg exp (primitive_sub ha hs.1 hs.2 le_rfl).symm

private theorem norm_exp_interval_le {C s t : ℝ} {a : ℝ → ℂ} (hst : s ≤ t)
    (ha : ∀ v ∈ Icc s t, ‖a v‖ ≤ C) :
    ‖exp (∫ v in s..t, a v)‖ ≤ Real.exp (C * (t - s)) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  refine (Complex.re_le_norm _).trans ?_
  have he : ‖∫ v in s..t, a v‖ ≤ C * |t - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun v hv => ha v (by rw [← uIcc_of_le hst]; exact uIoc_subset_uIcc hv))
  rwa [abs_of_nonneg (sub_nonneg.mpr hst)] at he

end Variation

section Frequency

private theorem frequency_regular {Ω : ℝ} {F : ℝ → ℂ} (hF : Continuous F)
    {α₀ : ℂ → ℂ} (h0c : ContinuousOn α₀ {w | w.im ≤ 0})
    (h0d : DifferentiableOn ℂ α₀ {w | w.im < 0}) {u : ℂ → ℝ → ℂ}
    (hu0 : ∀ w, w.im ≤ 0 → u w 0 = α₀ w)
    (hu : ∀ w, w.im ≤ 0 → ∀ s ≥ 0,
      HasDerivWithinAt (u w) (ansatzField Ω w (F s) (u w s)) (Ici 0) s)
    (hn : ∀ w, w.im ≤ 0 → ∀ s ≥ 0, ‖u w s‖ ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun w => u w T) {w | w.im ≤ 0} ∧
      DifferentiableOn ℂ (fun w => u w T) {w | w.im < 0} := by
  let S : Set ℂ := {w | w.im ≤ 0}
  obtain ⟨M, hM, hFM⟩ := (isCompact_Icc.image_of_continuousOn hF.continuousOn :
    IsCompact (F '' Icc 0 T)).isBounded.exists_pos_norm_le
  have hFbound (s : ℝ) (hs : s ∈ Icc 0 T) : ‖F s‖ ≤ M := hFM _ (mem_image_of_mem F hs)
  have uc (w : ℂ) (hw : w ∈ S) : ContinuousOn (u w) (Icc 0 T) :=
    fun s hs => ((hu w hw s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
  have hlocal (z : ℂ) (hz : z ∈ S) :
      (∀ s ∈ Icc 0 T, ContinuousWithinAt (fun w => u w s) S z) ∧
        (z.im < 0 → DifferentiableAt ℂ (fun w => u w T) z) := by
    let V := 𝓝[S] z
    let C := ‖z‖ + 1 + ‖(Ω : ℂ)‖ + M
    let D := Real.exp (C * T)
    let a (w : ℂ) (s : ℝ) := -I * (w - Ω) - F s * (u w s + u z s) / 2
    let E (w : ℂ) (s t : ℝ) := exp (∫ v in s..t, a w v)
    have hD : 0 < D := Real.exp_pos _
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hnear : ∀ᶠ w in V, w ∈ S ∧ ‖w‖ ≤ ‖z‖ + 1 := by
      filter_upwards [self_mem_nhdsWithin (s := S) (a := z),
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1))]
        with w hw hl
      refine ⟨hw, ?_⟩
      have hd : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hl
      have ht := norm_add_le (w - z) z
      rw [sub_add_cancel] at ht
      linarith
    have ha (w : ℂ) (hw : w ∈ S) : ContinuousOn (a w) (Icc 0 T) := continuousOn_const.sub
      ((hF.continuousOn.mul ((uc w hw).add (uc z hz))).div_const 2)
    have haB (w : ℂ) (hw : w ∈ S) (hwB : ‖w‖ ≤ ‖z‖ + 1) (s : ℝ) (hs : s ∈ Icc 0 T) :
        ‖a w s‖ ≤ C := by
      have hsum : ‖u w s + u z s‖ ≤ 2 := (norm_add_le _ _).trans
        (by linarith [hn w hw s hs.1, hn z hz s hs.1])
      have hFsum : ‖F s‖ * ‖u w s + u z s‖ ≤ M * 2 :=
        mul_le_mul (hFbound s hs) hsum (norm_nonneg _) hM.le
      calc
        _ ≤ ‖-I * (w - Ω)‖ + ‖F s * (u w s + u z s) / 2‖ := norm_sub_le _ _
        _ = ‖w - Ω‖ + ‖F s‖ * ‖u w s + u z s‖ / 2 := by
          rw [norm_mul, norm_neg, norm_I, one_mul, norm_div, norm_mul,
            ← Complex.ofReal_ofNat, norm_real, Real.norm_ofNat]
        _ ≤ _ := by linarith [norm_sub_le w (Ω : ℂ)]
    have hE (w : ℂ) (hw : w ∈ S) (hwB : ‖w‖ ≤ ‖z‖ + 1) (s t : ℝ)
        (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) : ‖E w s t‖ ≤ D := by
      apply (norm_exp_interval_le hst (fun v hv => haB w hw hwB v
        ⟨hs.trans hv.1, hv.2.trans ht⟩)).trans
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hC)
    have heq (w : ℂ) (hw : w ∈ S) (t : ℝ) (ht : 0 ≤ t) :
        u w t - u z t = E w 0 t * (α₀ w - α₀ z) +
          (-I * (w - z)) * (∫ s in (0 : ℝ)..t, E w s t * u z s) := by
      simpa only [E, a, hu0 w hw, hu0 z hz] using freq_difference Ω hF hu hw hz ht
    have hcont (t : ℝ) (ht : t ∈ Icc 0 T) : ContinuousWithinAt (fun w => u w t) S z := by
      have hsmall : Tendsto (fun w => D * (‖α₀ w - α₀ z‖ + ‖w - z‖ * T)) V (𝓝 0) := by
        have hz0 : Tendsto α₀ V (𝓝 (α₀ z)) := h0c z hz
        have hzId : Tendsto (fun w : ℂ => w) V (𝓝 z) := tendsto_id.mono_left nhdsWithin_le_nhds
        have h1 := (hz0.sub (tendsto_const_nhds (x := α₀ z))).norm
        have h2 := (hzId.sub (tendsto_const_nhds (x := z))).norm
        simpa only [sub_self, norm_zero, zero_mul, add_zero, mul_zero] using
          (h1.add (h2.mul (tendsto_const_nhds (x := T)))).const_mul D
      have hdiff : Tendsto (fun w => u w t - u z t) V (𝓝 0) := by
        apply squeeze_zero_norm' ?_ hsmall
        filter_upwards [hnear] with w hw
        have hJ : ‖∫ s in (0 : ℝ)..t, E w s t * u z s‖ ≤ D * t := by
          have hI : ‖∫ s in (0 : ℝ)..t, E w s t * u z s‖ ≤ D * |t - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => by
              rw [uIoc_of_le ht.1] at hs
              rw [norm_mul]
              exact (mul_le_of_le_one_right (norm_nonneg _) (hn z hz s hs.1.le)).trans
                (hE w hw.1 hw.2 s t hs.1.le hs.2 ht.2))
          rwa [sub_zero, abs_of_nonneg ht.1] at hI
        rw [heq w hw.1 t ht.1]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, norm_neg, norm_I, one_mul, mul_add]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (hE w hw.1 hw.2 0 t le_rfl ht.1 ht.2) (norm_nonneg _)
        · calc
            _ ≤ ‖w - z‖ * (D * t) := mul_le_mul_of_nonneg_left hJ (norm_nonneg _)
            _ ≤ ‖w - z‖ * (D * T) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ht.2 hD.le) (norm_nonneg _)
            _ = D * (‖w - z‖ * T) := by ring
      change Tendsto (fun w => u w t) V (𝓝 (u z t))
      simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_const_nhds (x := u z t))
    refine ⟨hcont, ?_⟩
    intro hzi
    have hpt (s : ℝ) (hs : s ∈ Icc 0 T) : Tendsto (fun w => a w s) V (𝓝 (a z s)) := by
      have hW : Tendsto (fun w : ℂ => w - Ω) V (𝓝 (z - Ω)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
      exact (hW.const_mul (-I)).sub
        (((hcont s hs).add tendsto_const_nhds).const_mul (F s) |>.div_const 2)
    have hInt (s : ℝ) (hs : s ∈ Icc 0 T) :
        Tendsto (fun w => ∫ v in s..T, a w v) V (𝓝 (∫ v in s..T, a z v)) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => C)
      · filter_upwards [hnear] with w hw
        have hsub : Ι s T ⊆ Icc 0 T := uIoc_subset_uIcc.trans (by
          rw [uIcc_of_le hs.2]
          exact Icc_subset_Icc_left hs.1)
        exact ((ha w hw.1).mono hsub).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [hnear] with w hw
        filter_upwards with v hv
        rw [uIoc_of_le hs.2] at hv
        exact haB w hw.1 hw.2 v ⟨hs.1.trans hv.1.le, hv.2⟩
      · exact intervalIntegrable_const
      · filter_upwards with v hv
        rw [uIoc_of_le hs.2] at hv
        exact hpt v ⟨hs.1.trans hv.1.le, hv.2⟩
    have hET (s : ℝ) (hs : s ∈ Icc 0 T) : Tendsto (fun w => E w s T) V (𝓝 (E z s T)) :=
      continuous_exp.continuousAt.tendsto.comp (hInt s hs)
    let J (w : ℂ) := ∫ s in (0 : ℝ)..T, E w s T * u z s
    have hJ : Tendsto J V (𝓝 (J z)) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => D)
      · filter_upwards [hnear] with w hw
        exact (((continuousOn_exp_sub_primitive (ha w hw.1)).mul (uc z hz)).mono
          (uIoc_subset_uIcc.trans (by rw [uIcc_of_le hT]))).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [hnear] with w hw
        filter_upwards with s hs
        rw [uIoc_of_le hT] at hs
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hn z hz s hs.1.le)).trans
          (hE w hw.1 hw.2 s T hs.1.le hs.2 le_rfl)
      · exact intervalIntegrable_const
      · filter_upwards with s hs
        rw [uIoc_of_le hT] at hs
        exact (hET s ⟨hs.1.le, hs.2⟩).mul_const (u z s)
    have hV : V = 𝓝 z := nhdsWithin_eq_nhds.mpr (mem_of_superset (lower_open.mem_nhds hzi)
      fun w hw => (show w.im < 0 from hw).le)
    have hle : 𝓝[≠] z ≤ V := hV.symm ▸ nhdsWithin_le_nhds
    have hzD := (h0d.differentiableAt (lower_open.mem_nhds hzi)).hasDerivAt
    apply HasDerivAt.differentiableAt (f' := E z 0 T * deriv α₀ z + (-I) * J z)
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim := (((hET 0 ⟨le_rfl, hT⟩).mono_left hle).mul hzD.tendsto_slope).add
      ((hJ.mono_left hle).const_mul (-I))
    apply hlim.congr'
    filter_upwards [hnear.filter_mono hle, self_mem_nhdsWithin (s := ({z} : Set ℂ)ᶜ) (a := z)]
      with w hw hwn
    have hnz : w ≠ z := hwn
    simp only [slope_fun_def_field, heq w hw.1 T hT]
    change E w 0 T * ((α₀ w - α₀ z) / (w - z)) + -I * J w =
      (E w 0 T * (α₀ w - α₀ z) + (-I * (w - z)) * J w) / (w - z)
    field_simp [sub_ne_zero.mpr hnz]
  refine ⟨fun z hz => (hlocal z hz).1 T ⟨hT, le_rfl⟩, ?_⟩
  intro z hz
  have hzl : z.im < 0 := hz
  exact ((hlocal z hzl.le).2 hzl).differentiableWithinAt

end Frequency

section Decay

private theorem frequency_decay {Ω : ℝ} {F : ℝ → ℂ} (hF : Continuous F)
    {α₀ : ℂ → ℂ} (h0 : Tendsto α₀ (comap im atBot ⊓ 𝓟 {w | w.im ≤ 0}) (𝓝 0))
    {u : ℂ → ℝ → ℂ} (hu0 : ∀ w, w.im ≤ 0 → u w 0 = α₀ w)
    (hu : ∀ w, w.im ≤ 0 → ∀ s ≥ 0,
      HasDerivWithinAt (u w) (ansatzField Ω w (F s) (u w s)) (Ici 0) s)
    (hn : ∀ w, w.im ≤ 0 → ∀ s ≥ 0, ‖u w s‖ ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun w => u w T) (comap im atBot ⊓ 𝓟 {w | w.im ≤ 0}) (𝓝 0) := by
  obtain ⟨M, hM, hFM⟩ := (isCompact_Icc.image_of_continuousOn hF.continuousOn :
    IsCompact (F '' Icc 0 T)).isBounded.exists_pos_norm_le
  have hFbound (s : ℝ) (hs : s ∈ Icc 0 T) : ‖F s‖ ≤ M := hFM _ (mem_image_of_mem F hs)
  have hdec (w : ℂ) (hw : w.im < 0) : ‖u w T‖ ≤ ‖α₀ w‖ + M / (-w.im) := by
    let A : ℂ := -I * (w - Ω)
    let B (s : ℝ) : ℂ := (conj (F s) - F s * u w s ^ 2) / 2
    let E (s : ℝ) : ℂ := exp (∫ _ in s..T, A)
    have huc : ContinuousOn (u w) (Icc 0 T) := fun _ hs =>
      ((hu w hw.le _ hs.1).mono Icc_subset_Ici_self).continuousWithinAt
    have hB : ContinuousOn B (Icc 0 T) :=
      ((continuous_conj.comp_continuousOn hF.continuousOn).sub
        (hF.continuousOn.mul (huc.pow 2))).div_const _
    have hBbound (s : ℝ) (hs : s ∈ Icc 0 T) : ‖B s‖ ≤ M := by
      have h2 : ‖u w s‖ ^ 2 ≤ 1 := by nlinarith [hn w hw.le s hs.1, norm_nonneg (u w s)]
      have hmul : ‖F s‖ * ‖u w s‖ ^ 2 ≤ M :=
        (mul_le_of_le_one_right (norm_nonneg _) h2).trans (hFbound s hs)
      dsimp only [B]
      rw [norm_div, ← Complex.ofReal_ofNat, norm_real, Real.norm_ofNat]
      apply (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
      rw [norm_conj, norm_mul, norm_pow]
      linarith [hFbound s hs]
    have heq : u w T = E 0 * α₀ w + ∫ s in (0 : ℝ)..T, E s * B s := by
      rw [← hu0 w hw.le]
      exact linear_variation hT (a := fun _ => A) continuousOn_const hB (by
        intro t ht
        refine ((hu w hw.le t ht.1).mono Icc_subset_Ici_self).congr_deriv ?_
        dsimp only [A, B]
        unfold ansatzField
        ring)
    have hE (s : ℝ) : ‖E s‖ = Real.exp ((T - s) * w.im) := by
      have hA : A.re = w.im := by
        simp [A, mul_re, neg_re, sub_im]
      rw [show E s = exp (((T - s : ℝ) : ℂ) * A) by simp [E, real_smul],
        Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hA]
    have hE0 : ‖E 0‖ ≤ 1 := by
      rw [hE, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hw.le)
    have hBound : ‖∫ s in (0 : ℝ)..T, E s * B s‖ ≤ M / (-w.im) := by
      let g (s : ℝ) := Real.exp ((T - s) * w.im) * M
      have hg : Continuous g := by unfold g; fun_prop
      have hG : ContinuousOn (fun s => E s * B s) (Icc 0 T) :=
        (continuousOn_exp_sub_primitive (a := fun _ => A) continuousOn_const).mul hB
      have hm : (∫ s in (0 : ℝ)..T, ‖E s * B s‖) ≤ ∫ s in (0 : ℝ)..T, g s := by
        apply intervalIntegral.integral_mono_on hT
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hT]
          exact hG.norm
        · exact hg.intervalIntegrable _ _
        · intro s hs
          rw [norm_mul, hE]
          exact mul_le_mul_of_nonneg_left (hBbound s hs) (Real.exp_pos _).le
      have hD (s : ℝ) : HasDerivAt (fun t => M / (-w.im) * Real.exp ((T - t) * w.im)) (g s) s := by
        have ht : HasDerivAt (fun t => M / (-w.im) * Real.exp ((T - t) * w.im))
            (M / (-w.im) * (Real.exp ((T - s) * w.im) * (-1 * w.im))) s :=
          (((hasDerivAt_id s).const_sub T).mul_const w.im).exp.const_mul (M / (-w.im))
        refine ht.congr_deriv ?_
        dsimp only [g]
        rw [neg_one_mul, mul_comm (Real.exp ((T - s) * w.im)), ← mul_assoc,
          div_mul_cancel₀ _ (neg_ne_zero.mpr hw.ne), mul_comm]
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)
        (hg.intervalIntegrable 0 T)
      have hcoef : 0 ≤ M / (-w.im) := div_nonneg hM.le (neg_pos.mpr hw).le
      refine (intervalIntegral.norm_integral_le_integral_norm hT).trans (hm.trans ?_)
      rw [hI, sub_self, zero_mul, Real.exp_zero, mul_one]
      exact sub_le_self _ (mul_nonneg hcoef (Real.exp_pos _).le)
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ hBound)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hE0
  let L := comap im atBot ⊓ 𝓟 {w : ℂ | w.im ≤ 0}
  have him : Tendsto im L atBot := tendsto_comap.mono_left inf_le_left
  have hminus : Tendsto (fun w : ℂ => -w.im) L atTop := tendsto_neg_atBot_atTop.comp him
  have hlimit : Tendsto (fun w : ℂ => ‖α₀ w‖ + M / (-w.im)) L (𝓝 0) := by
    simpa only [norm_zero, add_zero] using h0.norm.add (tendsto_const_nhds.div_atTop hminus)
  exact squeeze_zero_norm' ((him.eventually (eventually_lt_atBot 0)).mono hdec) hlimit

end Decay

private theorem conj_hasDerivWithinAt {u : ℝ → ℂ} {v : ℂ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u v s t) : HasDerivWithinAt (fun r => conj (u r)) (conj v) s t := by
  have h' := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt t
    h.hasFDerivWithinAt).hasDerivWithinAt
  change HasDerivWithinAt (fun r => conj (u r)) (conj ((1 : ℝ) • v)) s t at h'
  simpa only [one_smul] using! h'

/-- **The Lorentzian ansatz manifold is invariant and closes on the order parameter** (Ott and
Antonsen 2008, Sections III and IV.b and Eq. (14)). Let `K, Λ, Ω, ω₀` be real and let `α₀` lie in
the strict-real-boundary subclass `Admissible` of their invariant manifold (modulus `< 1` on the
real axis, where the manifold allows modulus `≤ 1`). Then there is a solution `r` of the
order-parameter equation (14) (`r' = orderField K Λ Ω ω₀ r`, derivative within `[0, ∞)` at every
`t ≥ 0`, one-sided at `0`) on `[0, ∞)` with `r 0 = conj (α₀ (ω₀ - i))`, such that:
* there is a family `α(w, t)` that, for each `w` with `Im w ≤ 0`, solves the ansatz equation
  `α(w, ·)' = ansatzField Ω w (K r(t) + Λ) α(w, ·)` on `[0, ∞)` (derivative within `[0, ∞)` at
  every `t ≥ 0`, one-sided at `0`) with `α(w, 0) = α₀ w`; and
* every such family satisfies, for every `t ≥ 0`: `α(·, t)` stays in the subclass `Admissible`,
  and `conj (r t) = ∫ α(ω, t) g_L(ω) dω` for the Lorentzian density `g_L = cauchyPDFReal ω₀ 1`
  with `Δ = 1` centred at `ω₀` (self-consistency, Eq. (7)).

Source: Ott and Antonsen (2008), Sections III and IV.b and Eq. (14). -/
theorem exists_order_parameter_invariant (K Λ Ω ω₀ : ℝ) (α₀ : ℂ → ℂ)
    (hα₀ : Admissible α₀) :
    ∃ r : ℝ → ℂ, r 0 = (starRingEnd ℂ) (α₀ (ω₀ - I)) ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt r (orderField K Λ Ω ω₀ (r t)) (Set.Ici 0) t) ∧
      (∃ α : ℂ → ℝ → ℂ, ∀ w : ℂ, w.im ≤ 0 → α w 0 = α₀ w ∧ ∀ t, 0 ≤ t →
          HasDerivWithinAt (α w) (ansatzField Ω w (K * r t + Λ) (α w t)) (Set.Ici 0) t) ∧
      ∀ α : ℂ → ℝ → ℂ, (∀ w : ℂ, w.im ≤ 0 → α w 0 = α₀ w ∧ ∀ t, 0 ≤ t →
          HasDerivWithinAt (α w) (ansatzField Ω w (K * r t + Λ) (α w t)) (Set.Ici 0) t) →
        ∀ t, 0 ≤ t → Admissible (fun w => α w t) ∧
          (starRingEnd ℂ) (r t) = ∫ ω : ℝ, α ω t * (cauchyPDFReal ω₀ 1 ω : ℂ) := by
  let p : ℂ := (ω₀ : ℂ) - I
  have hp : p.im ≤ 0 := by simp [p]
  obtain ⟨r, hrc, hr0, hrd, _⟩ := exists_order_solution K Λ Ω ω₀ (conj (α₀ p))
    (by simpa only [norm_conj] using norm_lt_one_lower hα₀ hp)
  let F (s : ℝ) : ℂ := K * r s + Λ
  have hF : Continuous F := (continuous_const.mul hrc).add continuous_const
  let S := {w : ℂ // w.im ≤ 0}
  have hchoose (w : S) := exists_unique_ansatz_solution K Λ Ω r hrc w (α₀ w)
    w.property (norm_lt_one_lower hα₀ w.property)
  choose v hv0 hvd hvn hvu using hchoose
  let u (w : ℂ) (s : ℝ) : ℂ := if h : w.im ≤ 0 then v ⟨w, h⟩ s else 0
  have hu (w : ℂ) (hw : w.im ≤ 0) : u w = v ⟨w, hw⟩ := by
    funext s
    simp only [u, dite_eq_left hw]
  have h₀ (w : ℂ) (hw : w.im ≤ 0) : u w 0 = α₀ w := by
    rw [hu w hw]
    exact hv0 ⟨w, hw⟩
  have hud (w : ℂ) (hw : w.im ≤ 0) (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (u w) (ansatzField Ω w (F s) (u w s)) (Ici 0) s := by
    rw [hu w hw]
    exact hvd ⟨w, hw⟩ s hs
  refine ⟨r, hr0, hrd, ⟨u, fun w hw => ⟨h₀ w hw, hud w hw⟩⟩, ?_⟩
  intro α hα t ht
  have hn (w : ℂ) (hw : w.im ≤ 0) (s : ℝ) (hs : 0 ≤ s) : ‖α w s‖ < 1 := by
    rw [hvu ⟨w, hw⟩ (α w) (hα w hw).1 (hα w hw).2 s hs]
    exact hvn ⟨w, hw⟩ s hs
  obtain ⟨hc, hd⟩ := frequency_regular hF hα₀.continuousOn hα₀.differentiableOn
    (fun w hw => (hα w hw).1) (fun w hw => (hα w hw).2)
    (fun w hw s hs => (hn w hw s hs).le) ht
  have hdec := frequency_decay hF hα₀.tendsto_zero (fun w hw => (hα w hw).1)
    (fun w hw => (hα w hw).2) (fun w hw s hs => (hn w hw s hs).le) ht
  have hadm : Admissible (fun w => α w t) :=
    ⟨fun w hw => (hn w hw t ht).le, hc, hd, fun x => hn x (by simp) t ht, hdec⟩
  refine ⟨hadm, ?_⟩
  have hconj0 : conj (r 0) = α₀ p := by rw [hr0, conj_conj]
  have hconjd (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun s => conj (r s))
        (ansatzField Ω p (F s) (conj (r s))) (Ici 0) s := by
    have h := conj_hasDerivWithinAt (hrd s hs)
    rw [conj_orderField] at h
    exact h
  calc
    conj (r t) = v ⟨p, hp⟩ t := hvu ⟨p, hp⟩ _ hconj0 hconjd t ht
    _ = α p t := (hvu ⟨p, hp⟩ (α p) (hα p hp).1 (hα p hp).2 t ht).symm
    _ = _ := (integral_lorentzian_one ω₀ hadm).symm

end WantedExt.Biology.Neuroscience.OttAntonsenWanted
