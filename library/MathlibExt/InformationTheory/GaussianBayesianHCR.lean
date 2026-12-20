/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
import MathlibExt.Probability.Statistics.Contiguity
import MathlibExt.Probability.Moments.CorrelationCauchySchwarz
import MathlibExt.Probability.ContinuousDistributions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology
open MathlibExt.Probability.Statistics.Contiguity (gaussianReal_withDensity_exp)
open MathlibExt.Probability.ContinuousDistributions (integral_sub_sq_gaussianReal)

namespace InformationTheory

private abbrev J (s v : ℝ≥0) := (gaussianReal 0 s).prod (gaussianReal 0 v)

private def shift (h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + h, z.2 - h)

private def weight (s v : ℝ≥0) (h : ℝ) (z : ℝ × ℝ) : ℝ :=
  exp (h / s * z.1 - h / v * z.2 -
    h ^ 2 * ((s : ℝ)⁻¹ + (v : ℝ)⁻¹) / 2)

private lemma scalar_shift (t : ℝ≥0) (ht : 0 < (t : ℝ)) (h : ℝ) :
    (gaussianReal 0 t).withDensity
      (fun x => ENNReal.ofReal (exp ((h / t) * x - (h / t) ^ 2 * t / 2))) =
      (gaussianReal 0 t).map (fun x => x + h) := by
  rw [gaussianReal_withDensity_exp, gaussianReal_map_add_const, zero_add,
    div_mul_cancel₀ _ ht.ne']

private lemma density_shift (s v : ℝ≥0) (hs : 0 < (s : ℝ)) (hv : 0 < (v : ℝ))
    (h : ℝ) :
    (J s v).withDensity (fun z => ENNReal.ofReal (weight s v h z)) =
      (J s v).map (shift h) := by
  let f := fun x : ℝ => ENNReal.ofReal (exp ((h / s) * x - (h / s) ^ 2 * s / 2))
  let g := fun x : ℝ => ENNReal.ofReal (exp (((-h) / v) * x - ((-h) / v) ^ 2 * v / 2))
  have factor (z : ℝ × ℝ) : ENNReal.ofReal (weight s v h z) = f z.1 * g z.2 := by
    dsimp only [f, g, weight]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 2
    field_simp [hs.ne', hv.ne']; ring
  calc
    _ = ((gaussianReal 0 s).withDensity f).prod ((gaussianReal 0 v).withDensity g) := by
      rw [prod_withDensity (show Measurable f by dsimp [f]; fun_prop)
        (show Measurable g by dsimp [g]; fun_prop)]
      exact congrArg (J s v).withDensity (funext factor)
    _ = _ := by
      dsimp only [f, g]
      rw [scalar_shift s hs h, scalar_shift v hv (-h),
        Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
      rfl

private lemma transport (s v : ℝ≥0) (hs : 0 < (s : ℝ)) (hv : 0 < (v : ℝ))
    (h : ℝ) (F : ℝ × ℝ → ℝ) (hF : Measurable F) :
    (∫ z, weight s v h z * F z ∂J s v) = ∫ z, F (shift h z) ∂J s v := by
  calc
    _ = ∫ z, F z ∂(J s v).withDensity (fun z => ENNReal.ofReal (weight s v h z)) := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun z => ENNReal.ofReal (weight s v h z)) by
          unfold weight; fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change weight s v h z * F z = (ENNReal.ofReal (weight s v h z)).toReal • F z
        rw [ENNReal.toReal_ofReal (show 0 ≤ weight s v h z from (exp_pos _).le), smul_eq_mul]
    _ = _ := by
      rw [density_shift s v hs hv h,
        integral_map (show Measurable (shift h) by unfold shift; fun_prop).aemeasurable
          hF.aestronglyMeasurable]

private lemma weight_moments (s v : ℝ≥0) (hs : 0 < (s : ℝ)) (hv : 0 < (v : ℝ))
    (h : ℝ) :
    let L := weight s v h
    let C := (s : ℝ)⁻¹ + (v : ℝ)⁻¹
    MemLp L 2 (J s v) ∧ (∫ z, (L z - 1) ^ 2 ∂J s v) = exp (h ^ 2 * C) - 1 := by
  intro L C
  have hm : Measurable L := by change Measurable (fun z => weight s v h z); unfold weight; fun_prop
  have mean : (∫ z, L z ∂J s v) = 1 := by
    simpa only [L, mul_one, integral_const, probReal_univ, one_smul] using
      transport s v hs hv h (fun _ => (1 : ℝ)) measurable_const
  have translated (z) : L (shift h z) = exp (h ^ 2 * C) * L z := by
    dsimp only [L, weight, shift, C]
    rw [← exp_add]
    congr 1
    field_simp [hs.ne', hv.ne']; ring
  have second : (∫ z, L z ^ 2 ∂J s v) = exp (h ^ 2 * C) := by
    calc
      _ = ∫ z, L (shift h z) ∂J s v := by
        simpa only [pow_two, L] using transport s v hs hv h L hm
      _ = ∫ z, exp (h ^ 2 * C) * L z ∂J s v :=
        integral_congr_ae (ae_of_all _ translated)
      _ = _ := by rw [integral_const_mul, mean, mul_one]
  have hi₂ : Integrable (fun z => L z ^ 2) (J s v) :=
    Integrable.of_integral_ne_zero (second ▸ (exp_pos _).ne')
  have lp : MemLp L 2 (J s v) := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi₂
  have hi₁ : Integrable L (J s v) := lp.integrable (by norm_num)
  refine ⟨lp, ?_⟩
  have expand : (fun z => (L z - 1) ^ 2) = fun z => (L z ^ 2 - 2 * L z) + 1 := by
    funext z; ring
  have hi₃ : Integrable (fun z => L z ^ 2 - 2 * L z) (J s v) := hi₂.sub (hi₁.const_mul 2)
  rw [expand, integral_add hi₃ (integrable_const _),
    integral_sub hi₂ (hi₁.const_mul 2), integral_const_mul, second, mean]
  simp only [integral_const, probReal_univ, one_smul]
  ring

private lemma small_shift_bound {C R : ℝ} (hC : 0 < C)
    (h : ∀ δ : ℝ, δ ^ 2 ≤ (exp (δ ^ 2 * C) - 1) * R) : C⁻¹ ≤ R := by
  have slope : Tendsto (fun u : ℝ => (exp u - 1) / u) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  have lim : Tendsto (fun u : ℝ => ((exp u - 1) / u) * R) (𝓝[>] 0) (𝓝 R) := by
    simpa using slope.mul_const R
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  have hh := h (sqrt (u / C))
  rw [sq_sqrt (div_pos hu hC).le, div_mul_cancel₀ _ hC.ne'] at hh
  calc
    C⁻¹ = (u / C) / u := by field_simp [hu.ne', hC.ne']
    _ ≤ ((exp u - 1) * R) / u := div_le_div_of_nonneg_right hh hu.le
    _ = _ := by ring

private lemma linear_error (s v : ℝ≥0) (a b : ℝ) :
    let f := fun z : ℝ × ℝ => a * z.1 + b * z.2
    MemLp f 2 (J s v) ∧ (∫ z, f z ^ 2 ∂J s v) = a ^ 2 * s + b ^ 2 * v := by
  intro f
  have h₁ : HasLaw Prod.fst (gaussianReal 0 s) (J s v) := measurePreserving_fst.hasLaw
  have h₂ : HasLaw Prod.snd (gaussianReal 0 v) (J s v) := measurePreserving_snd.hasLaw
  have lp₁ : MemLp (fun z : ℝ × ℝ => z.1) 2 (J s v) := h₁.memLp (memLp_id_gaussianReal 2)
  have lp₂ : MemLp (fun z : ℝ × ℝ => z.2) 2 (J s v) := h₂.memLp (memLp_id_gaussianReal 2)
  have m₁ : (∫ z, z.1 ^ 2 ∂J s v) = (s : ℝ) := by
    change ∫ z, ((fun x : ℝ => x ^ 2) ∘ Prod.fst) z ∂J s v = _
    rw [h₁.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)]
    simpa using integral_sub_sq_gaussianReal 0 s
  have m₂ : (∫ z, z.2 ^ 2 ∂J s v) = (v : ℝ) := by
    change ∫ z, ((fun x : ℝ => x ^ 2) ∘ Prod.snd) z ∂J s v = _
    rw [h₂.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)]
    simpa using integral_sub_sq_gaussianReal 0 v
  have m₁₂ : (∫ z, z.1 * z.2 ∂J s v) = 0 := by
    rw [integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x)]
    simp [integral_id_gaussianReal]
  refine ⟨(lp₁.const_mul a).add (lp₂.const_mul b), ?_⟩
  have expand : (fun z => f z ^ 2) = fun z : ℝ × ℝ =>
      (a ^ 2 * z.1 ^ 2 + (2 * a * b) * (z.1 * z.2)) + b ^ 2 * z.2 ^ 2 := by
    funext z; dsimp only [f]; ring
  have i₁ := lp₁.integrable_sq.const_mul (a ^ 2)
  have i₂ := lp₂.integrable_sq.const_mul (b ^ 2)
  have i₁₂ : Integrable (fun z : ℝ × ℝ => (2*a*b)*(z.1*z.2)) (J s v) :=
    (lp₁.integrable_mul lp₂).const_mul (2 * a * b)
  have i₁m : Integrable (fun z : ℝ × ℝ => a ^ 2 * z.1 ^ 2 + (2*a*b)*(z.1*z.2)) (J s v) :=
    i₁.add i₁₂
  rw [expand, integral_add i₁m i₂, integral_add i₁ i₁₂]
  simp only [integral_const_mul, m₁, m₂, m₁₂, mul_zero, add_zero]

/-- **The Gaussian Bayesian HCR bound is sharp in the sample-mean experiment.**

Let the independent signal and noise be centered normal with variances $s,v>0$.
The statistician observes only their sum. Opposite shifts of size $h$ preserve
that sum and have joint Pearson divergence $\exp(h^2(1/s+1/v))-1$. For every
measurable estimator with square-integrable error, this divergence times its
Bayes squared risk is at least $h^2$. The resulting small-shift bound is attained
by the linear estimator with coefficient $s/(s+v)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024, §29.1.2, (29.6), pp. 577–578, Example 29.1,
p. 578, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>. The
example uses prior variance $s$ and sample-mean noise variance $1/n$. Here the
likelihood ratio and risk calculation are proved for every positive $v$, in
signal/noise coordinates; raw-sample sufficiency is not asserted. -/
theorem gaussian_bayesian_hcr (s v : ℝ≥0) (hs : 0 < (s : ℝ)) (hv : 0 < (v : ℝ)) :
    let Q := (gaussianReal 0 s).prod (gaussianReal 0 v)
    let C := (s : ℝ)⁻¹ + (v : ℝ)⁻¹
    let L := fun (h : ℝ) (z : ℝ × ℝ) =>
      exp (h / s * z.1 - h / v * z.2 - h ^ 2 * C / 2)
    let e := fun (T : ℝ → ℝ) (z : ℝ × ℝ) => z.1 - T (z.1 + z.2)
    let R := fun T => ∫ z, e T z ^ 2 ∂Q
    let best := fun x : ℝ => (s : ℝ) / (s + (v : ℝ)) * x
    (∀ h : ℝ,
      Q.withDensity (fun z => ENNReal.ofReal (L h z)) =
        Q.map (fun z => (z.1 + h, z.2 - h)) ∧
      (∫ z, (L h z - 1) ^ 2 ∂Q) = exp (h ^ 2 * C) - 1) ∧
    (∀ T : ℝ → ℝ, Measurable T → MemLp (e T) 2 Q →
      (∀ h : ℝ, h ^ 2 ≤ (exp (h ^ 2 * C) - 1) * R T) ∧ C⁻¹ ≤ R T) ∧
    MemLp (e best) 2 Q ∧ R best = C⁻¹ := by
  intro Q C L e R best
  have hC : 0 < C := add_pos (inv_pos.mpr hs) (inv_pos.mpr hv)
  refine ⟨fun h => ⟨density_shift s v hs hv h, (weight_moments s v hs hv h).2⟩, ?_, ?_⟩
  · intro T hm lp
    have he : Measurable (e T) := measurable_fst.sub (hm.comp (measurable_fst.add measurable_snd))
    have hi := lp.integrable (by norm_num)
    have finiteShift (h : ℝ) : h ^ 2 ≤ (exp (h ^ 2 * C) - 1) * R T := by
      obtain ⟨lw, chi⟩ := weight_moments s v hs hv h
      let D := fun z => L h z - 1
      have ld : MemLp D 2 Q := lw.sub (memLp_const (1 : ℝ))
      have same (z : ℝ × ℝ) : e T (shift h z) = e T z + h := by
        change z.1 + h - T ((z.1 + h) + (z.2 - h)) = (z.1 - T (z.1 + z.2)) + h
        rw [show (z.1 + h) + (z.2 - h) = z.1 + z.2 by ring]
        ring
      have cross : (∫ z, D z * e T z ∂Q) = h := by
        calc
          _ = ∫ z, L h z * e T z - e T z ∂Q := by
            apply integral_congr_ae
            exact ae_of_all _ fun z => by dsimp only [D]; ring
          _ = (∫ z, e T (shift h z) ∂Q) - ∫ z, e T z ∂Q := by
            have hiL : Integrable (fun z => L h z * e T z) Q := lw.integrable_mul lp
            rw [integral_sub hiL hi]
            exact congrArg (fun x => x - ∫ z, e T z ∂Q) (transport s v hs hv h (e T) he)
          _ = _ := by
            simp_rw [same]
            rw [integral_add hi (integrable_const h)]
            simp
      have cs := CDIS.cauchy_schwarz ld lp
      have hh := pow_le_pow_left₀ (abs_nonneg _) (cs.1.trans cs.2.1) 2
      rw [sq_abs, cross, sq_sqrt (mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _))] at hh
      change h ^ 2 ≤ (∫ z, (weight s v h z - 1) ^ 2 ∂J s v) * R T at hh
      rwa [chi] at hh
    exact ⟨finiteShift, small_shift_bound hC finiteShift⟩
  · let a := (s : ℝ) / ((s : ℝ) + v)
    have idErr : e best = fun z : ℝ × ℝ => (1 - a) * z.1 + (-a) * z.2 := by
      funext z; dsimp only [e, best, a]; ring
    obtain ⟨hl, hr⟩ := linear_error s v (1 - a) (-a)
    constructor
    · rwa [idErr]
    · change (∫ z, e best z ^ 2 ∂Q) = C⁻¹
      rw [idErr, hr]
      have hd : (s : ℝ) + v ≠ 0 := (add_pos hs hv).ne'
      have hc' : (s : ℝ)⁻¹ + (v : ℝ)⁻¹ = ((s : ℝ) + v) / (s * (v : ℝ)) := by
        field_simp [hs.ne', hv.ne']; ring
      dsimp only [a, C]
      rw [hc', inv_div]
      field_simp [hd]; ring

end InformationTheory
