/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.ParametricIntegral
import MathlibExt.Analysis.LaplaceTransform.DampedFourier
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# A causal susceptibility on the upper half-plane

Dominated integration gives boundary continuity and boundedness for a real `L¹` kernel.
Positive exponential damping permits complex differentiation without a moment hypothesis.
Plancherel identifies horizontal-line energy and the causal boundary energy. Uniform continuity,
Riemann–Lebesgue decay on fixed lines and decay at large heights give uniform decay on the
closed half-plane. Conjugation gives crossing symmetry and boundary parity.

Sources: E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, 2nd ed., Oxford
University Press, 1948, Theorem 95, pp. 128–131; J. D. Jackson, *Classical Electrodynamics*,
3rd ed., Wiley, 1999, Section 7.10, Eqs. (7.108)–(7.115), pp. 330–333; H. M. Nussenzveig,
*Causality and Dispersion Relations*, Academic Press, 1972, Chapter 1.
-/

open MeasureTheory
open scoped ENNReal Topology

namespace MathlibExt.Physics

private theorem kernel_norm_le (ω : ℂ) (hω : 0 ≤ ω.im) (t : ℝ) (ht : 0 ≤ t) :
    ‖Complex.exp (Complex.I * ω * (t : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : (Complex.I * ω * (t : ℂ)).re = -ω.im * t := by simp
  rw [hre, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω) ht

private theorem response_measurable (χ : ℝ → ℝ) (hχ : MemLp χ 1 volume) (ω : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ => (χ t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))) volume := by
  exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hχ.aestronglyMeasurable).mul
    (by fun_prop : Continuous (fun t : ℝ =>
      Complex.exp (Complex.I * ω * (t : ℂ)))).aestronglyMeasurable

private theorem response_integrable (χ : ℝ → ℝ) (hχ : MemLp χ 1 volume)
    (ω : ℂ) (hω : 0 ≤ ω.im) :
    IntegrableOn (fun t : ℝ => (χ t : ℂ) *
      Complex.exp (Complex.I * ω * (t : ℂ))) (Set.Ioi 0) := by
  apply ((memLp_one_iff_integrable.mp hχ).norm.restrict).mono'
    (response_measurable χ hχ ω).restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (kernel_norm_le ω hω t (le_of_lt ht))

private theorem response_continuous (χ : ℝ → ℝ) (hχ : MemLp χ 1 volume) :
    ContinuousOn (fun ω : ℂ => ∫ t : ℝ in Set.Ioi 0,
      (χ t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))) {ω : ℂ | 0 ≤ ω.im} := by
  apply continuousOn_of_dominated
    (bound := fun t : ℝ => ‖χ t‖)
  · intro ω _
    exact (response_measurable χ hχ ω).restrict
  · intro ω hω
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_right (norm_nonneg _) (kernel_norm_le ω hω t (le_of_lt ht))
  · exact (memLp_one_iff_integrable.mp hχ).norm.restrict
  · exact Filter.Eventually.of_forall fun t =>
      (by fun_prop : Continuous (fun ω : ℂ =>
        (χ t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ)))).continuousOn

private theorem response_bound (χ : ℝ → ℝ) (hχ : MemLp χ 1 volume)
    (ω : ℂ) (hω : 0 ≤ ω.im) :
    ‖∫ t : ℝ in Set.Ioi 0,
      (χ t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))‖ ≤
      (eLpNorm χ 1 volume).toReal := by
  calc
    _ ≤ ∫ t : ℝ in Set.Ioi 0, ‖χ t‖ := by
      apply norm_integral_le_of_norm_le (memLp_one_iff_integrable.mp hχ).norm.restrict
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real]
      exact mul_le_of_le_one_right (norm_nonneg _) (kernel_norm_le ω hω t (le_of_lt ht))
    _ ≤ ∫ t : ℝ, ‖χ t‖ := integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (memLp_one_iff_integrable.mp hχ).norm
    _ = _ := by
      rw [integral_norm_eq_lintegral_eNorm hχ.aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm hχ.aestronglyMeasurable]

private theorem exp_sub_le (z w : ℂ) (hz : z.re ≤ 0) (hw : w.re ≤ 0) :
    ‖Complex.exp z - Complex.exp w‖ ≤ ‖z - w‖ := by
  have hc : Convex ℝ {u : ℂ | u.re ≤ 0} := by
    intro u hu v hv a b ha hb hab
    change Complex.reCLM (a • u + b • v) ≤ 0
    rw [map_add, map_smul, map_smul]
    change a * u.re + b * v.re ≤ 0
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu)
      (mul_nonpos_of_nonneg_of_nonpos hb hv)
  simpa only [one_mul] using hc.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun u _ => (Complex.hasDerivAt_exp u).hasDerivWithinAt)
    (fun u hu => by rw [Complex.norm_exp, Real.exp_le_one_iff]; exact hu) hw hz

private theorem response_uniform (χ : ℝ → ℝ) (hχ : MemLp χ 1 volume) :
    UniformContinuousOn (fun ω : ℂ => ∫ t : ℝ in Set.Ioi 0,
      (χ t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))) {ω : ℂ | 0 ≤ ω.im} := by
  let B : ℂ → ℝ := fun δ => ∫ t : ℝ in Set.Ioi 0, ‖χ t‖ * min (t * ‖δ‖) 2
  have hBmeas (δ : ℂ) : AEStronglyMeasurable
      (fun t : ℝ => ‖χ t‖ * min (t * ‖δ‖) 2) (volume.restrict (Set.Ioi 0)) :=
    (hχ.aestronglyMeasurable.norm.mul
      (by fun_prop : Continuous (fun t : ℝ => min (t * ‖δ‖) 2)).aestronglyMeasurable).restrict
  have hBbound (δ : ℂ) : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      ‖‖χ t‖ * min (t * ‖δ‖) 2‖ ≤ ‖χ t‖ * 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (norm_nonneg _) (le_min (mul_nonneg ht.le (norm_nonneg _)) (by norm_num)))]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
  have hBi (δ : ℂ) : Integrable
      (fun t : ℝ => ‖χ t‖ * min (t * ‖δ‖) 2) (volume.restrict (Set.Ioi 0)) :=
    ((memLp_one_iff_integrable.mp hχ).norm.mul_const 2).restrict.mono' (hBmeas δ) (hBbound δ)
  have hc : ContinuousAt B 0 := continuousAt_of_dominated
    (Filter.Eventually.of_forall hBmeas) (Filter.Eventually.of_forall hBbound)
    ((memLp_one_iff_integrable.mp hχ).norm.mul_const 2).restrict
    (Filter.Eventually.of_forall fun t =>
      (by fun_prop : Continuous (fun δ : ℂ => ‖χ t‖ * min (t * ‖δ‖) 2)).continuousAt)
  have hB0 : B 0 = 0 := by simp [B]
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, ?_⟩
  intro ω hω ζ hζ hωζ
  have hsmall : B (ω - ζ) < ε := by
    have hh := hδε (x := ω - ζ) (by simpa only [dist_zero_right, dist_eq_norm, sub_zero] using hωζ)
    rw [hB0, dist_zero_right, Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans_lt hh
  apply lt_of_le_of_lt ?_ hsmall
  rw [dist_eq_norm, ← integral_sub (response_integrable χ hχ ω hω)
    (response_integrable χ hχ ζ hζ)]
  apply norm_integral_le_of_norm_le (hBi (ω - ζ))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← mul_sub, norm_mul, Complex.norm_real]
  apply mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  apply le_min
  · have h1 : (Complex.I * ω * (t : ℂ)).re ≤ 0 := by
      simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω) ht.le
    have h2 : (Complex.I * ζ * (t : ℂ)).re ≤ 0 := by
      simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hζ) ht.le
    have hh := exp_sub_le _ _ h1 h2
    have heq : Complex.I * ω * (t : ℂ) - Complex.I * ζ * (t : ℂ) =
        Complex.I * (ω - ζ) * (t : ℂ) := by ring
    rw [heq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht] at hh
    simpa only [mul_comm] using hh
  · exact (norm_sub_le _ _).trans
      (by have h1 := kernel_norm_le ω hω t ht.le
          have h2 := kernel_norm_le ζ hζ t ht.le
          linarith)

private theorem damped_moment_bound (a : ℝ) (ha : 0 < a) (t : ℝ) :
    t * Real.exp (-a * t) ≤ 1 / a := by
  have h := (Real.mul_exp_neg_le_exp_neg_one (a * t)).trans
    (Real.exp_le_one_iff.mpr (by linarith : -(1 : ℝ) ≤ 0))
  have h' : a * t * Real.exp (-a * t) ≤ 1 := by simpa only [neg_mul] using h
  apply (le_div_iff₀ ha).mpr
  nlinarith [h']

private theorem response_differentiable (χ : ℝ → ℝ) (hχ : MemLp χ 1 volume) :
    DifferentiableOn ℂ (fun ω : ℂ => ∫ t : ℝ in Set.Ioi 0,
      (χ t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))) {ω : ℂ | 0 < ω.im} := by
  intro ω hω
  change 0 < ω.im at hω
  let a : ℝ := ω.im / 2
  have ha : 0 < a := half_pos hω
  let s : Set ℂ := {z | a < z.im}
  have hs : s ∈ nhds ω := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
    (by dsimp [s, a]; linarith)
  let G : ℂ → ℝ → ℂ := fun z t =>
    (χ t : ℂ) * (Complex.exp (Complex.I * z * (t : ℂ)) * (Complex.I * (t : ℂ)))
  have hG : AEStronglyMeasurable (G ω) (volume.restrict (Set.Ioi 0)) := by
    exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hχ.aestronglyMeasurable).mul
      (by fun_prop : Continuous (fun t : ℝ =>
        Complex.exp (Complex.I * ω * (t : ℂ)) *
          (Complex.I * (t : ℂ)))).aestronglyMeasurable).restrict
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F := fun z t => (χ t : ℂ) * Complex.exp (Complex.I * z * (t : ℂ)))
    (F' := G) (bound := fun t : ℝ => ‖χ t‖ * (1 / a)) hs
    (Filter.Eventually.of_forall fun z => (response_measurable χ hχ z).restrict)
    (response_integrable χ hχ ω hω.le) hG
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz
      have hzt : -z.im * t ≤ -a * t := by
        exact mul_le_mul_of_nonneg_right (neg_le_neg hz.le) ht.le
      have hmoment : t * Real.exp (-z.im * t) ≤ 1 / a :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hzt) ht.le).trans
          (damped_moment_bound a ha t)
      dsimp [G]
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, one_mul, Complex.norm_exp,
        Real.norm_eq_abs, abs_of_pos ht]
      change ‖χ t‖ * (Real.exp _ * t) ≤ ‖χ t‖ * (1 / a)
      have hre : (Complex.I * z * (t : ℂ)).re = -z.im * t := by simp
      rw [hre]
      nlinarith [norm_nonneg (χ t)])
    ((memLp_one_iff_integrable.mp hχ).norm.mul_const (1 / a)).restrict
    (Filter.Eventually.of_forall fun t z _ => by
      simpa only [G, id_eq, mul_one] using
        (((hasDerivAt_id z).const_mul Complex.I).mul_const (t : ℂ)).cexp.const_mul (χ t : ℂ))
  exact hd.2.differentiableAt.differentiableWithinAt

private theorem response_height_decay (χ : ℝ → ℝ) (hχ : MemLp χ 1 volume) :
    ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, 0 < Y ∧ ∀ ω : ℂ,
      Y ≤ ω.im → ‖∫ t : ℝ in Set.Ioi 0,
        (χ t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))‖ < ε := by
  let D : ℝ → ℝ := fun y => ∫ t : ℝ in Set.Ioi 0, ‖χ t‖ * Real.exp (-y * t)
  have hmeas (y : ℝ) : AEStronglyMeasurable
      (fun t : ℝ => ‖χ t‖ * Real.exp (-y * t)) (volume.restrict (Set.Ioi 0)) :=
    (hχ.aestronglyMeasurable.norm.mul
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (-y * t))).aestronglyMeasurable).restrict
  have hbound (y : ℝ) (hy : 0 ≤ y) : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      ‖‖χ t‖ * Real.exp (-y * t)‖ ≤ ‖χ t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) ht.le))
  have hD : Filter.Tendsto D Filter.atTop (nhds 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence
      (f := fun _ : ℝ => (0 : ℝ)) (bound := fun t => ‖χ t‖)
      (Filter.Eventually.of_forall hmeas)
      (Filter.eventually_atTop.mpr ⟨0, fun y hy => hbound y hy⟩)
      (memLp_one_iff_integrable.mp hχ).norm.restrict
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.tendsto_id.const_mul_atTop ht)
        simpa [Function.comp_def, mul_comm] using he.const_mul ‖χ t‖)
    simpa only [integral_zero] using hh
  intro ε hε
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp (hD.eventually (gt_mem_nhds hε))
  refine ⟨max Y 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro ω hω
  have hω0 : 0 ≤ ω.im := (le_max_right Y 1).trans hω |>.trans' zero_le_one
  apply lt_of_le_of_lt ?_ (hY ω.im ((le_max_left Y 1).trans hω))
  apply norm_integral_le_of_norm_le
    ((memLp_one_iff_integrable.mp hχ).norm.restrict.mono' (hmeas ω.im) (hbound ω.im hω0))
  filter_upwards with t
  rw [norm_mul, Complex.norm_real, Complex.norm_exp]
  have hre : (Complex.I * ω * (t : ℂ)).re = -ω.im * t := by simp
  rw [hre]

private theorem response_line_fourier (χ : ℝ → ℝ) (hχ : MemLp χ 1 volume)
    (y : ℝ) (hy : 0 ≤ y) (x : ℝ) :
    (∫ t : ℝ in Set.Ioi 0, (χ t : ℂ) *
      Complex.exp (Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ))) =
      FourierTransform.fourier ((Set.Ioi 0).indicator
        (fun t : ℝ => Real.exp (-y * t) • (χ t : ℂ))) (-x / (2 * Real.pi)) := by
  have hg : Integrable ((Set.Ioi 0).indicator
      (fun t : ℝ => Real.exp (-y * t) • (χ t : ℂ))) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    apply (memLp_one_iff_integrable.mp hχ).norm.restrict.mono'
    · exact ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-y * t))).aestronglyMeasurable.smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hχ.aestronglyMeasurable)).restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) ht.le))
  have hh := (MetaMathlibExt.hasLaplace_damped_fourier (σ := y) hg).1
    (-x / (2 * Real.pi))
  have heq : (y : ℂ) + ↑(2 * Real.pi * (-x / (2 * Real.pi))) * Complex.I =
      -(Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    have hscale : 2 * Real.pi * (-x / (2 * Real.pi)) = -x := by
      field_simp [Real.pi_ne_zero]
    rw [hscale]
    apply Complex.ext <;> simp
  dsimp only at hh
  rw [heq] at hh
  rw [← hh.2, laplace]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [neg_neg, smul_eq_mul]
  exact mul_comm _ _

private theorem response_frequency_decay (χ : ℝ → ℝ) (hχ : MemLp χ 1 volume)
    (y : ℝ) (hy : 0 ≤ y) :
    Filter.Tendsto (fun x : ℝ => ∫ t : ℝ in Set.Ioi 0, (χ t : ℂ) *
      Complex.exp (Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)))
      (Filter.cocompact ℝ) (nhds 0) := by
  have hscale : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  let e := (Homeomorph.neg ℝ).trans (Homeomorph.mulRight₀ (2 * Real.pi)⁻¹ (inv_ne_zero hscale))
  have ht : Filter.Tendsto (fun x : ℝ => -x / (2 * Real.pi))
      (Filter.cocompact ℝ) (Filter.cocompact ℝ) :=
    e.toCocompactMap.cocompact_tendsto'
  exact ((Real.zero_at_infty_fourier ((Set.Ioi 0).indicator
    (fun t : ℝ => Real.exp (-y * t) • (χ t : ℂ)))).comp ht).congr
      (fun x => (response_line_fourier χ hχ y hy x).symm)

private theorem response_line_energy (χ : ℝ → ℝ) (hL1 : MemLp χ 1 volume)
    (hL2 : MemLp χ 2 volume) (y : ℝ) (hy : 0 ≤ y) :
    let F : ℂ → ℂ := fun ω => ∫ t : ℝ in Set.Ioi 0,
      (χ t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))
    MemLp (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I)) 2 volume ∧
      (∫ x : ℝ, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) =
        (2 * Real.pi) * ∫ t : ℝ in Set.Ioi 0, (χ t ^ 2) * Real.exp (-2 * y * t) := by
  intro F
  let f : ℝ → ℂ := (Set.Ioi 0).indicator
    (fun t : ℝ => Real.exp (-y * t) • (χ t : ℂ))
  have hfm : AEStronglyMeasurable f volume :=
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-y * t))).aestronglyMeasurable.smul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hL1.aestronglyMeasurable)).indicator measurableSet_Ioi
  have hfn : ∀ᵐ t ∂volume, ‖f t‖ ≤ ‖χ t‖ := Filter.Eventually.of_forall fun t => by
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp only [f, Set.indicator_of_mem ht, norm_smul, Complex.norm_real]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) ht.le))
    · simp only [f, Set.indicator_of_notMem ht, norm_zero]
      exact norm_nonneg _
  have hf1 : Integrable f := memLp_one_iff_integrable.mp (hL1.of_le hfm hfn)
  have hf2 : MemLp f 2 volume := hL2.of_le hfm hfn
  let U : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
  let K : ℝ → ℂ := fun x => F (((-(2 * Real.pi) * x : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  have hscale : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hK (x : ℝ) : K x = FourierTransform.fourier f x := by
    dsimp [K, F]
    rw [response_line_fourier χ hL1 y hy]
    change FourierTransform.fourier f (-(-(2 * Real.pi) * x) / (2 * Real.pi)) =
      FourierTransform.fourier f x
    field_simp [Real.pi_ne_zero]
  have hKm : Continuous K := (response_continuous χ hL1).comp_continuous
    (by fun_prop : Continuous (fun x : ℝ =>
      (((-(2 * Real.pi) * x : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
    (fun x => by simpa using hy)
  have hae : K =ᵐ[volume] (FourierTransform.fourier U : Lp ℂ 2 volume) := by
    apply ae_eq_of_integral_contDiff_smul_eq hKm.locallyIntegrable
      ((Lp.memLp (FourierTransform.fourier U)).locallyIntegrable (by norm_num))
    intro φ hφ hφc
    let ψ := (hφc.comp_left Complex.ofReal_zero).toSchwartzMap
      (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ φ))
    have hpair := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner ψ.integrable hf1
    rw [flip_innerₗ] at hpair
    have hdist := congrArg (fun T : TemperedDistribution ℝ ℂ => T ψ)
      (Lp.fourier_toTemperedDistribution_eq U)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      smul_eq_mul] at hdist
    change (∫ t, ψ t * K t) = ∫ t, ψ t * (FourierTransform.fourier U) t
    simp_rw [hK]
    calc
      _ = ∫ t, (FourierTransform.fourier ψ) t * f t := by
        simpa using! hpair.symm
      _ = ∫ t, (FourierTransform.fourier ψ) t * U t := by
        apply integral_congr_ae
        filter_upwards [hf2.coeFn_toLp] with t ht
        rw [show U t = f t from ht]
      _ = _ := hdist
  have hK2 : MemLp K 2 volume := (memLp_congr_ae hae).mpr
    (Lp.memLp (FourierTransform.fourier U))
  have hnorm : (∫ x : ℝ, ‖K x‖ ^ 2) = ∫ t : ℝ, ‖f t‖ ^ 2 := by
    have hn := congrArg (RCLike.re : ℂ → ℝ) (Lp.inner_fourier_eq U U)
    rw [L2.inner_def, L2.inner_def, ← integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ)
      (FourierTransform.fourier U) (FourierTransform.fourier U)),
      ← integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) U U)] at hn
    simp only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow] at hn
    calc
      _ = ∫ x : ℝ, ‖(FourierTransform.fourier U) x‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hae] with x hx
        rw [hx]
      _ = ∫ t : ℝ, ‖U t‖ ^ 2 := hn
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hf2.coeFn_toLp] with t ht
        rw [show U t = f t from ht]
  have hline (x : ℝ) : F ((x : ℂ) + (y : ℂ) * Complex.I) = K (x / (-(2 * Real.pi))) := by
    dsimp [K]
    congr 2
    field_simp [hscale]
  have hline_m : AEStronglyMeasurable
      (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I)) volume :=
    ((response_continuous χ hL1).comp_continuous
      (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I))
      (fun x => by simpa using hy)).aestronglyMeasurable
  have hlinorm : Integrable
      (fun x : ℝ => ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) volume := by
    simp_rw [hline]
    exact hK2.norm.integrable_sq.comp_div (neg_ne_zero.mpr hscale)
  refine ⟨(memLp_two_iff_integrable_sq_norm hline_m).mpr hlinorm, ?_⟩
  simp_rw [hline]
  rw [Measure.integral_comp_div (fun u : ℝ => ‖K u‖ ^ 2) (-(2 * Real.pi)),
    abs_neg, abs_of_pos (mul_pos zero_lt_two Real.pi_pos),
    smul_eq_mul, hnorm]
  congr 1
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp only [f, Set.indicator_of_mem ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [← Real.exp_nat_mul]
      norm_num only
      have he : (2 : ℝ) * (-y * t) = -2 * y * t := by ring
      rw [he]
      ring
    · simp only [f, Set.indicator_of_notMem ht, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem response_decay (χ : ℝ → ℝ) (hχ : MemLp χ 1 volume) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ ω : ℂ, 0 ≤ ω.im → R ≤ ‖ω‖ →
      ‖∫ t : ℝ in Set.Ioi 0,
        (χ t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))‖ < ε := by
  classical
  let F : ℂ → ℂ := fun ω => ∫ t : ℝ in Set.Ioi 0,
    (χ t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))
  intro ε hε
  obtain ⟨Y, hY, hh⟩ := response_height_decay χ hχ ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (response_uniform χ hχ) (ε / 2) (half_pos hε)
  obtain ⟨t, hts, ht, hcover⟩ := isCompact_Icc.finite_cover_balls (s := Set.Icc 0 Y) hδ
  let : Fintype t := ht.fintype
  have hfrequency : ∀ c : t, ∃ r : ℝ, ∀ x : ℝ, r < |x| →
      ‖F ((x : ℂ) + (c.val : ℂ) * Complex.I)‖ < ε / 2 := by
    intro c
    have hf := response_frequency_decay χ hχ c.val (hts c.property).1
    have hv := hf.eventually (Metric.ball_mem_nhds (0 : ℂ) (half_pos hε))
    simp only [dist_zero_right] at hv
    rw [← Metric.cobounded_eq_cocompact] at hv
    obtain ⟨r, _, hr⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ)).eventually_iff.mp hv
    refine ⟨r, fun x hx => hr ?_⟩
    simpa only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs, not_le] using hx
  choose r hr using hfrequency
  obtain ⟨C, hC⟩ := (Set.finite_range r).bddAbove
  refine ⟨max 1 (C + Y + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro ω hω hR
  by_cases hheight : Y ≤ ω.im
  · exact hh ω hheight
  have hymem : ω.im ∈ Set.Icc 0 Y := ⟨hω, (lt_of_not_ge hheight).le⟩
  rcases Set.mem_iUnion.mp (hcover hymem) with ⟨c, hc⟩
  rcases Set.mem_iUnion.mp hc with ⟨hct, hball⟩
  let ζ : ℂ := (ω.re : ℂ) + (c : ℂ) * Complex.I
  have hζ : 0 ≤ ζ.im := by simpa [ζ] using (hts hct).1
  have hdiff : ω - ζ = ((ω.im - c : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [ζ]
  have hgap : dist ω ζ < δ := by
    rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact hball
  have hFF := hu ω hω ζ hζ hgap
  have hnorm := Complex.norm_le_abs_re_add_abs_im ω
  rw [abs_of_nonneg hω] at hnorm
  have hlarge := (le_max_right 1 (C + Y + 1)).trans hR
  have hrc : r ⟨c, hct⟩ ≤ C := hC (Set.mem_range_self (f := r) (⟨c, hct⟩ : t))
  have hbase := hr ⟨c, hct⟩ ω.re (by nlinarith [hymem.2])
  change ‖F ω‖ < ε
  calc
    ‖F ω‖ = ‖(F ω - F ζ) + F ζ‖ := by rw [sub_add_cancel]
    _ ≤ ‖F ω - F ζ‖ + ‖F ζ‖ := norm_add_le _ _
    _ < ε := by
      rw [dist_eq_norm] at hFF
      change ‖F ζ‖ < ε / 2 at hbase
      linarith

private theorem response_crossing (χ : ℝ → ℝ) (ω : ℂ) :
    (∫ t : ℝ in Set.Ioi 0,
      (χ t : ℂ) * Complex.exp (Complex.I * (-star ω) * (t : ℂ))) =
      star (∫ t : ℝ in Set.Ioi 0,
        (χ t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))) := by
  change _ = (starRingEnd ℂ) _
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
      mul_neg, neg_mul]
    rfl

private theorem energy_finite (χ : ℝ → ℝ) (hχ : MemLp χ 2 volume) :
    ENNReal.ofReal (2 * Real.pi) * (∫⁻ t : ℝ, ENNReal.ofReal (χ t ^ 2)) < ⊤ := by
  have hi : Integrable (fun t : ℝ => χ t ^ 2) volume := hχ.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun t => sq_nonneg (χ t))]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- A real causal kernel in `L¹(ℝ) ∩ L²(ℝ)` has susceptibility
`F(ω) = ∫₀^∞ χ(t) exp(iωt) dt`, holomorphic on the open upper half-plane and continuous,
uniformly continuous and bounded by `‖χ‖₁` on its closure. Its Hardy `H²` condition is expressed
by square-integrable horizontal lines with a common finite bound. Its boundary squared norm
is exactly `2π ∫ℝ |χ(t)|² dt`. The susceptibility vanishes uniformly at infinity throughout
the closed upper half-plane and satisfies `F(-conj ω) = conj (F ω)` there; on the real axis,
its real part is even and its imaginary part is odd. All integrals use Lebesgue measure.

Sources: E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, 2nd ed., Oxford
University Press, 1948, Theorem 95, pp. 128–131; J. D. Jackson, *Classical Electrodynamics*,
3rd ed., Wiley, 1999, Section 7.10, Eqs. (7.108)–(7.115), pp. 330–333; H. M. Nussenzveig,
*Causality and Dispersion Relations*, Academic Press, 1972, Chapter 1. -/
public theorem causalSusceptibility_upperHalfPlane (χ : ℝ → ℝ)
    (hcausal : ∀ t : ℝ, t < 0 → χ t = 0)
    (hL1 : MemLp χ 1 volume) (hL2 : MemLp χ 2 volume) :
    let F : ℂ → ℂ := fun ω =>
      ∫ t : ℝ in Set.Ioi 0, (χ t : ℂ) * Complex.exp (Complex.I * ω * (t : ℂ))
    let E : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ t : ℝ, ENNReal.ofReal (χ t ^ 2)
    DifferentiableOn ℂ F {ω : ℂ | 0 < ω.im} ∧
    ContinuousOn F {ω : ℂ | 0 ≤ ω.im} ∧
    UniformContinuousOn F {ω : ℂ | 0 ≤ ω.im} ∧
    (∀ ω : ℂ, 0 ≤ ω.im → ‖F ω‖ ≤ (eLpNorm χ 1 volume).toReal) ∧
    (∀ y : ℝ, 0 < y →
      MemLp (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I)) 2 volume ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)) ≤ E) ∧
    (∫⁻ x : ℝ, ENNReal.ofReal (‖F (x : ℂ)‖ ^ 2)) = E ∧
    E < ⊤ ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ ω : ℂ, 0 ≤ ω.im → R ≤ ‖ω‖ → ‖F ω‖ < ε) ∧
    (∀ ω : ℂ, 0 ≤ ω.im → F (-star ω) = star (F ω)) ∧
    (∀ x : ℝ, (F ((-x : ℝ) : ℂ)).re = (F (x : ℂ)).re) ∧
    (∀ x : ℝ, (F ((-x : ℝ) : ℂ)).im = -(F (x : ℂ)).im)
    := by
  intro F E
  have hs (ω : ℂ) : F (-star ω) = star (F ω) := response_crossing χ ω
  have hE : E = ENNReal.ofReal ((2 * Real.pi) * ∫ t : ℝ, χ t ^ 2) := by
    rw [ENNReal.ofReal_mul (mul_pos zero_lt_two Real.pi_pos).le,
      ofReal_integral_eq_lintegral_ofReal hL2.integrable_sq
        (Filter.Eventually.of_forall fun t => sq_nonneg (χ t))]
  have hsupport : (∫ t : ℝ in Set.Ioi 0, χ t ^ 2) = ∫ t : ℝ, χ t ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
    by_cases hp : t ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hp]
    · have hneg : t < 0 := lt_of_le_of_ne (not_lt.mp hp) ht
      rw [Set.indicator_of_notMem hp, hcausal t hneg, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  refine ⟨response_differentiable χ hL1, response_continuous χ hL1,
    response_uniform χ hL1, response_bound χ hL1, ?_, ?_, energy_finite χ hL2,
    response_decay χ hL1, fun ω _ => hs ω, ?_, ?_⟩
  · intro y hy
    obtain ⟨hm, he⟩ := response_line_energy χ hL1 hL2 y hy.le
    refine ⟨hm, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hm.norm.integrable_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg
        (‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖)), hE, he]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (mul_pos zero_lt_two Real.pi_pos).le
    calc
      _ ≤ ∫ t : ℝ in Set.Ioi 0, χ t ^ 2 := by
        apply integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
          hL2.integrable_sq.restrict
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_le_of_le_one_right (sq_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hy.le) ht.le))
      _ = _ := hsupport
  · obtain ⟨hm, he⟩ := response_line_energy χ hL1 hL2 0 le_rfl
    simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero,
      Real.exp_zero, mul_one] at hm he
    rw [← ofReal_integral_eq_lintegral_ofReal hm.norm.integrable_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg (‖F (x : ℂ)‖)), hE, he, hsupport]
  · intro x
    have h := congrArg Complex.re (hs (x : ℂ))
    simpa only [Complex.conj_ofReal, Complex.ofReal_neg, Complex.star_def,
      Complex.conj_re] using h
  · intro x
    have h := congrArg Complex.im (hs (x : ℂ))
    simpa only [Complex.conj_ofReal, Complex.ofReal_neg, Complex.star_def,
      Complex.conj_im] using h

end MathlibExt.Physics
