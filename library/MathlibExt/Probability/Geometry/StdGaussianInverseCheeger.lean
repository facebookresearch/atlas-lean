/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLS
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Distributions.StdGaussianHyperplane
import MathlibExt.Probability.Distributions.GaussianDensity
import MathlibExt.Probability.Martingale.BipowerVariation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The inverse Cheeger constant of the standard Gaussian

A central half-space gives the sharpness direction. For the inequality for all measurable sets,
rotate two independent Gaussian points through a quarter circle. Along this path the velocity
is an independent Gaussian, so the expected absolute directional derivative is the gradient
norm times the first absolute moment of a standard normal. Apply this estimate to the truncated
distance to the set: its derivative vanishes both on the set and outside its enlargement.
-/

open MeasureTheory ProbabilityTheory Metric Set Filter Real
open scoped NNReal ENNReal Topology RealInnerProductSpace
open MathlibExt.Probability.Distributions.StdGaussianHyperplane

namespace MathlibExt.Probability.KLS

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem twice_sqrt_half_pi : 2 * √(π / 2) = √(2 * π) := by
  calc 2 * √(π / 2) = √((2 : ℝ) ^ 2) * √(π / 2) := by rw [Real.sqrt_sq (by norm_num)]
    _ = √(2 ^ 2 * (π / 2)) := (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = √(2 * π) := by congr 1; ring

/-- Test the boundary quotient on a central half-space. The normal marginal is standard normal,
and the closed enlargement is contained in the half-space with threshold increased by its radius. -/
private theorem halfspace_lower (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal (√(π / 2)) ≤ inverseCheegerConstant (stdGaussian (E n)) := by
  let u := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u]
  let H (s : ℝ) := {x : E n | ⟪u, x⟫ ≤ s}
  have hm : Continuous (fun x : E n => ⟪u, x⟫) := continuous_const.inner continuous_id
  have hmass (s : ℝ) : stdGaussian (E n) (H s) = ENNReal.ofReal (cdf (gaussianReal 0 1) s) := by
    rw [ofReal_cdf, ← map_inner_stdGaussian hu, Measure.map_apply hm.measurable measurableSet_Iic]
    rfl
  have h0 : stdGaussian (E n) (H 0) = ENNReal.ofReal (1 / 2) := by
    rw [hmass, cdf_gaussianReal_zero]
  have hsub (ε : ℝ) (hε : 0 < ε) : cthickening ε (H 0) ⊆ H ε := by
    intro x hx
    have hd : ENNReal.ofReal ⟪u, x⟫ ≤ infEDist x (H 0) := by
      apply Metric.le_infEDist.mpr
      intro y hy
      rw [edist_dist, dist_eq_norm]
      apply ENNReal.ofReal_le_ofReal
      calc ⟪u, x⟫ ≤ ⟪u, x - y⟫ := by
              rw [inner_sub_right]; linarith [show ⟪u, y⟫ ≤ 0 from hy]
        _ ≤ ‖x - y‖ := by simpa [hu] using real_inner_le_norm u (x - y)
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp (hd.trans (mem_cthickening_iff.mp hx))
  have hder := (hasDerivAt_stdNormal_cdf 0).tendsto_slope_zero_right
  have hdens : outerMinkowskiBoundary (stdGaussian (E n)) (H 0) ≤
      ENNReal.ofReal (gaussianPDFReal 0 1 0) := by
    refine liminf_le_of_le ?_ ?_
    · isBoundedDefault
    · intro b hb
      apply ge_of_tendsto (ENNReal.tendsto_ofReal hder)
      filter_upwards [hb, self_mem_nhdsWithin] with ε hεb hε
      have hp : 0 < ε := hε
      refine hεb.trans ?_
      calc (stdGaussian (E n) (cthickening ε (H 0)) - stdGaussian (E n) (H 0)) /
              ENNReal.ofReal ε ≤ (stdGaussian (E n) (H ε) - stdGaussian (E n) (H 0)) /
              ENNReal.ofReal ε := ENNReal.div_le_div_right
                (tsub_le_tsub_right (measure_mono (hsub ε hp)) _) _
        _ = _ := by
          rw [hmass, hmass, ← ENNReal.ofReal_sub _ (cdf_nonneg _ _), ← ENNReal.ofReal_div_of_pos hp]
          simp [div_eq_inv_mul]
  have hs : 0 < √(π / 2) := by positivity
  apply ENNReal.inv_le_inv.mp
  rw [inverseCheegerConstant, inv_inv]
  have hcoeff : cheegerCoefficient (stdGaussian (E n)) ≤
      outerMinkowskiBoundary (stdGaussian (E n)) (H 0) /
        min (stdGaussian (E n) (H 0)) (1 - stdGaussian (E n) (H 0)) :=
    sInf_le ⟨H 0, (isClosed_le hm continuous_const).measurableSet,
      by rw [h0]; positivity, by rw [h0]; norm_num, rfl⟩
  refine hcoeff.trans ?_
  rw [h0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, min_self]
  refine (ENNReal.div_le_div_right hdens _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos hs]
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, zero_pow (by decide : 2 ≠ 0),
    neg_zero, zero_div, exp_zero, ← twice_sqrt_half_pi]
  field_simp
  norm_num

private noncomputable abbrev γ (n : ℕ) := stdGaussian (E n)
private noncomputable abbrev rot {n : ℕ} (θ : ℝ) := ContinuousLinearMap.rotation (E := E n) θ

private theorem integral_abs_dual {n : ℕ} (L : E n →L[ℝ] ℝ) :
    ∫ x, |L x| ∂γ n = (2 / √(2 * π)) * ‖L‖ := by
  have hmap : (γ n).map L = (gaussianReal 0 1).map (‖L‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact Real.coe_toNNReal _ (sq_nonneg _)
  calc ∫ x, |L x| ∂γ n = ∫ t, |t| ∂(γ n).map L := (integral_map (by fun_prop) (by fun_prop)).symm
    _ = ∫ t, |‖L‖ * t| ∂gaussianReal 0 1 := by rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    _ = _ := by
      simp_rw [abs_mul, abs_of_nonneg (norm_nonneg L)]
      have h : (2 : ℝ) / π = 2 ^ 2 / (2 * π) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [integral_const_mul, Martingale.integral_abs_gaussianReal, h,
        Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num), mul_comm]

private theorem rot_deriv {n : ℕ} (p : E n × E n) (t : ℝ) :
    HasDerivAt (fun s => (rot s p).1) (rot t p).2 t :=
  ((hasDerivAt_cos t).smul_const p.1).add ((hasDerivAt_sin t).smul_const p.2)

private theorem rot_lip {n : ℕ} (p : E n × E n) :
    LipschitzWith (‖p.1‖₊ + ‖p.2‖₊) (fun s => (rot s p).1) := by
  rw [← lipschitzOnWith_univ]
  apply (convex_univ : Convex ℝ (univ : Set ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun t _ => (rot_deriv p t).hasDerivWithinAt)
  intro t _
  change ‖-sin t • p.1 + cos t • p.2‖ ≤ ‖p.1‖ + ‖p.2‖
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_neg, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)

/-- Rotate two independent Gaussian points. Differentiating the first coordinate gives the
second coordinate, which is independent of the first and still standard Gaussian. -/
private theorem covariance_bound {n : ℕ} {f g : E n → ℝ} (hf : LipschitzWith 1 f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) :
    (∫ x, g x ∂γ n) * (∫ x, f x ∂γ n) - (∫ x, g x * f x ∂γ n) ≤
      (π / 2 * (2 / √(2 * π))) * ∫ x, ‖fderiv ℝ f x‖ ∂γ n := by
  let P := (γ n).prod (γ n)
  let F (t : ℝ) (p : E n × E n) := g p.1 * f (rot t p).1
  let D (p : E n × E n) := fderiv ℝ f p.1 p.2
  have hmD : Measurable D := by
    have heval : Continuous (fun p : (E n →L[ℝ] ℝ) × E n => p.1 p.2) := by fun_prop
    exact heval.measurable.comp
      (((measurable_fderiv ℝ f).comp measurable_fst).prodMk measurable_snd)
  have hmAbs : Measurable (fun p => |D p|) := continuous_abs.measurable.comp hmD
  have hdf (x : E n) : ‖fderiv ℝ f x‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hf
  have hI : Integrable (fun x : E n => ‖x‖) (γ n) := IsGaussian.integrable_fun_id.norm
  have hDI : Integrable (fun p => |D p|) P := by
    apply (hI.comp_snd (γ n)).mono' hmAbs.aestronglyMeasurable
    apply ae_of_all
    intro p
    rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
    exact ((fderiv ℝ f p.1).le_opNorm p.2).trans (mul_le_of_le_one_left (norm_nonneg _) (hdf _))
  have hDIval : (∫ p, |D p| ∂P) = (2 / √(2 * π)) * ∫ x, ‖fderiv ℝ f x‖ ∂γ n := by
    rw [integral_prod _ hDI, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => integral_abs_dual (fderiv ℝ f x))
  have hrot (t : ℝ) : MeasurePreserving (rot t) P P :=
    ⟨(rot t).continuous.measurable, IsGaussian.map_rotation_eq_self (by simp) _⟩
  have hdiff : ∀ᵐ x ∂γ n, DifferentiableAt ℝ f x := by
    have hac : γ n ≪ volume := by
      rw [γ, MetaMathlibExt.stdGaussian_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
    exact hac.ae_le hf.ae_differentiableAt
  let G (t : ℝ) (p : E n × E n) := g p.1 * D (rot t p)
  have hder (t : ℝ) : HasDerivAt (fun s => ∫ p, F s p ∂P) (∫ p, G t p ∂P) t := by
    have hfm (s : ℝ) : Measurable (F s) :=
      (hg.comp measurable_fst).mul (hf.continuous.measurable.comp (rot s).continuous.fst.measurable)
    apply (hasDerivAt_integral_of_dominated_loc_of_lip (μ := P) (F := F) (s := univ)
      (bound := fun p : E n × E n => ‖p.1‖ + ‖p.2‖) univ_mem
      (.of_forall fun s => (hfm s).aestronglyMeasurable) ?_ ?_ ?_ ?_ ?_).2
    · apply (integrable_const M).mono' (hfm t).aestronglyMeasurable
      exact ae_of_all _ fun p => by
        change |g p.1 * f (rot t p).1| ≤ M
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hg1 _)).trans (hM _)
    · exact ((hg.comp measurable_fst).mul
        (hmD.comp (rot t).continuous.measurable)).aestronglyMeasurable
    · apply ae_of_all
      intro p
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro s t
      have h := (hf.comp (rot_lip p)).dist_le_mul s t
      simp only [one_mul, NNReal.coe_add, coe_nnNorm, Real.dist_eq] at h
      dsimp only [F]
      simp only [Real.dist_eq, ← mul_sub, abs_mul, Real.coe_nnabs,
        abs_of_nonneg (add_nonneg (norm_nonneg p.1) (norm_nonneg p.2))]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg1 _)).trans h
    · exact (hI.comp_fst (γ n)).add (hI.comp_snd (γ n))
    · filter_upwards [((hrot t).quasiMeasurePreserving.fst.tendsto_ae hdiff)] with p hp
      exact (hp.hasFDerivAt.comp_hasDerivAt t (rot_deriv p t)).const_mul _
  have hb (t : ℝ) : ‖∫ p, G t p ∂P‖ ≤ ∫ p, |D p| ∂P := by
    have heq : (∫ p, |D (rot t p)| ∂P) = ∫ p, |D p| ∂P := by
      rw [← integral_map (hrot t).measurable.aemeasurable hmAbs.aestronglyMeasurable,
        (hrot t).map_eq]
    rw [← heq]
    apply norm_integral_le_of_norm_le ((hrot t).integrable_comp_of_integrable hDI)
    exact ae_of_all _ fun p => by
      change |g p.1 * D (rot t p)| ≤ |D (rot t p)|
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hg1 _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := π / 2)
    (fun t _ => (hder t).hasDerivWithinAt) (fun t _ => hb t) _ (right_mem_Icc.mpr (by positivity))
  have hEnd : (∫ p, F (π / 2) p ∂P) = (∫ x, g x ∂γ n) * ∫ x, f x ∂γ n := by
    simpa only [F, rot, ContinuousLinearMap.rotation_apply, cos_pi_div_two, sin_pi_div_two,
      zero_smul, one_smul, zero_add] using (integral_prod_mul (μ := γ n) (ν := γ n) g f)
  have hStart : (∫ p, F 0 p ∂P) = ∫ x, g x * f x ∂γ n := by
    simpa [F, rot, ContinuousLinearMap.rotation_apply, P] using
      (integral_fun_fst (μ := γ n) (ν := γ n) (fun x => g x * f x))
  rw [hEnd, hStart, Real.norm_eq_abs, sub_zero, hDIval] at h
  linarith [le_abs_self ((∫ x, g x ∂γ n) * (∫ x, f x ∂γ n) - ∫ x, g x * f x ∂γ n)]

/-- A finite-radius estimate. The truncated distance has zero derivative on the set (a global
minimum) and outside its enlargement (a global maximum). This needs no boundary regularity. -/
private theorem layer_bound {n : ℕ} {A : Set (E n)} (hA : MeasurableSet A) (hne : A.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    2 * (γ n).real A * (1 - (γ n).real (cthickening r A)) * r ≤
      (π / 2 * (2 / √(2 * π))) * ((γ n).real (cthickening r A) - (γ n).real A) := by
  classical
  let B := cthickening r A
  have hB : MeasurableSet B := isClosed_cthickening.measurableSet
  have hAB : A ⊆ B := subset_closure.trans (closure_subset_cthickening r A)
  let f (x : E n) := min (infDist x A) r
  have hf : LipschitzWith 1 f := (lipschitz_infDist_pt A).min_const r
  have hf0 (x) : 0 ≤ f x := le_min infDist_nonneg hr.le
  have hfr (x) : f x ≤ r := min_le_right _ _
  have hM (x) : |f x| ≤ r := by simpa only [abs_of_nonneg (hf0 x)] using hfr x
  have hfi : Integrable f (γ n) := (integrable_const r).mono' hf.continuous.aestronglyMeasurable
    (ae_of_all _ hM)
  have hon {x} (hx : x ∈ A) : f x = 0 := by simp [f, infDist_zero_of_mem hx, hr.le]
  have hoff {x} (hx : x ∉ B) : f x = r := by
    apply min_eq_right
    apply le_of_not_ge
    exact fun h => hx ((ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) hr.le).mpr h)
  let g (x : E n) := 2 * A.indicator (fun _ => (1 : ℝ)) x - 1
  have hgm : Measurable g := ((measurable_const.indicator hA).const_mul _).sub_const _
  have hg1 (x) : |g x| ≤ 1 := by
    by_cases hx : x ∈ A <;> norm_num [g, hx]
  have hgI : (∫ x, g x ∂γ n) = 2 * (γ n).real A - 1 := by
    rw [show g = fun x => 2 * A.indicator (fun _ => (1 : ℝ)) x - 1 from rfl,
      integral_sub (((integrable_const _).indicator hA).const_mul _) (integrable_const _),
      integral_const_mul, integral_indicator_const _ hA, integral_const]; simp
  have hgf (x) : g x * f x = -f x := by by_cases hx : x ∈ A <;> simp [g, *]
  have hmean : (1 - (γ n).real B) * r ≤ ∫ x, f x ∂γ n := by
    rw [← probReal_compl_eq_one_sub hB, ← smul_eq_mul, ← integral_indicator_const _ hB.compl]
    apply integral_mono ((integrable_const _).indicator hB.compl) hfi
    intro x
    by_cases hx : x ∈ B
    · simpa [hx] using hf0 x
    · simp [hx, hoff hx]
  have hgrad : (∫ x, ‖fderiv ℝ f x‖ ∂γ n) ≤ (γ n).real B - (γ n).real A := by
    rw [← measureReal_sdiff hAB hA, ← integral_indicator_one (hB.diff hA)]
    apply integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
      ((integrable_const _).indicator (hB.diff hA))
    apply ae_of_all
    intro x
    by_cases ha : x ∈ A
    · have hmin : IsLocalMin f x := .of_forall (fun z => by rw [hon ha]; exact hf0 z)
      simp [ha, hmin.fderiv_eq_zero]
    · by_cases hb : x ∈ B
      · rw [indicator_of_mem (show x ∈ B \ A from ⟨hb, ha⟩)]
        exact norm_fderiv_le_of_lipschitz ℝ hf
      · have hmax : IsLocalMax f x := .of_forall (fun z => by rw [hoff hb]; exact hfr z)
        simp [hb, hmax.fderiv_eq_zero]
  have h := covariance_bound hf hM hgm hg1
  simp_rw [hgf] at h
  rw [hgI, integral_neg] at h
  change _ ≤ _ * ((γ n).real B - _)
  have h1 := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2 * (γ n).real A by positivity)
  have h2 := mul_le_mul_of_nonneg_left hgrad (show 0 ≤ π / 2 * (2 / √(2 * π)) by positivity)
  linarith

private theorem sharp_boundary {n : ℕ} {A : Set (E n)} (hA : MeasurableSet A)
    (hpos : 0 < γ n A) :
    ENNReal.ofReal (min ((γ n).real A) (1 - (γ n).real A) / √(π / 2)) ≤
      outerMinkowskiBoundary (γ n) A := by
  let p := (γ n).real A
  let c := √(π / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hp : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hC : π / 2 * (2 / √(2 * π)) = c := by
    rw [show √(2 * π) = 2 * c from twice_sqrt_half_pi.symm]
    field_simp
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ π / 2)]
  have hm : min p (1 - p) ≤ 2 * p * (1 - p) := by
    rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h]; nlinarith [mul_nonneg hp (sub_nonneg.mpr h)]
    · rw [min_eq_right h]; nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr h)]
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (min p (1 - p) / (c + 2 * p * r)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (min p (1 - p) / c))) := by
    apply ENNReal.tendsto_ofReal
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    have hh : ContinuousAt (fun r : ℝ => min p (1 - p) / (c + 2 * p * r)) 0 := by
      fun_prop (disch := simpa using hc.ne')
    simpa only [mul_zero, add_zero] using hh.tendsto
  rw [← ht.liminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have h := layer_bound hA (nonempty_of_measure_ne_zero hpos.ne') hr'
  rw [hC] at h
  rw [← ofReal_measureReal (μ := γ n) (s := A),
    ← ofReal_measureReal (μ := γ n) (s := cthickening r A),
    ← ENNReal.ofReal_sub _ measureReal_nonneg, ← ENNReal.ofReal_div_of_pos hr']
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (by positivity) hr']
  change 2 * p * (1 - _) * r ≤ c * (_ - p) at h
  nlinarith [mul_le_mul_of_nonneg_right hm hr'.le]

/-- **Inverse Cheeger constant of the standard Gaussian.** For every $n \ge 1$, the standard
Gaussian measure on $\mathbb{R}^n$ has inverse Cheeger constant exactly $\sqrt{\pi/2}$.

Source: optimizationproblems `constants/20c.md`, classical Gaussian row;
the Gaussian isoperimetric theorem supplies the minimizing half-space claim. -/
public theorem stdGaussian_inverseCheeger (n : ℕ) (hn : 0 < n) :
    inverseCheegerConstant
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) =
        ENNReal.ofReal (Real.sqrt (Real.pi / 2)) := by
  refine le_antisymm ?_ (halfspace_lower n hn)
  apply ENNReal.inv_le_inv.mp
  rw [inverseCheegerConstant, inv_inv]
  apply le_sInf
  rintro v ⟨A, hA, hpos, hlt, rfl⟩
  have hmin : 0 < min (γ n A) (1 - γ n A) := lt_min hpos (tsub_pos_of_lt hlt)
  apply (ENNReal.le_div_iff_mul_le (Or.inl hmin.ne') (Or.inl (ne_top_of_le_ne_top
    (measure_ne_top (γ n) A) (min_le_left _ _)))).mpr
  refine le_trans ?_ (sharp_boundary hA hpos)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_min,
    ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one, ofReal_measureReal,
    div_eq_mul_inv (min _ _), mul_comm]

end MathlibExt.Probability.KLS
