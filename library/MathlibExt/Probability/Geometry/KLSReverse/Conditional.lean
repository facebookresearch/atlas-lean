/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSReverse.Covariance
public import MathlibExt.Probability.Geometry.KLS
import MathlibExt.Analysis.PDE.GaussianSmoothing
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Conditional expectation for Gaussian observations

Both halves of the averaging step use the same exponential tilt: the prior is either the
original law or volume. The latter gives the ordinary Gaussian average.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ContDiff Topology ProbabilityTheory RealInnerProductSpace
open MathlibExt.Probability.ThinShell

@[expose] public section
namespace MathlibExt.Probability.KLS.Reverse

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Conditional law given a Gaussian observation `y` with noise covariance `h` times the
identity, when `h > 0` and the Gaussian weight is integrable with positive mass. -/
noncomputable def posterior (μ : Measure E) (h : ℝ) (y : E) : Measure E :=
  μ.tilted (shellTilt (h⁻¹ • y) h⁻¹)

/-- The integral of `f` against `posterior μ h y`. For `Prior μ` and `h > 0` this measure
has mass one. -/
noncomputable def avg (μ : Measure E) (h : ℝ) (f : E → ℝ) (y : E) : ℝ :=
  ∫ x, f x ∂posterior μ h y

/-- Integrate `avg μ h f` against the tilt of volume. For `Prior μ` and `h > 0`, this computes
the expectation of a bounded measurable `f` after a Gaussian observation and resampling from
the posterior. For `μ = 0` the integral is zero, even for the constant one. -/
noncomputable def step (μ : Measure E) (h : ℝ) (f : E → ℝ) : E → ℝ :=
  avg volume h (avg μ h f)

/-- A nonzero measure with a log-concave Lebesgue density for which every positive Gaussian
damping has finite integral. This includes log-concave probability densities and volume. -/
def Prior (μ : Measure E) : Prop :=
  μ ≠ 0 ∧ (∃ p, IsLogConcaveDensity p ∧ μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) ∧
    ∀ a : ℝ, 0 < a → Integrable (fun x => exp (-a * ‖x‖ ^ 2)) μ

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h : ℝ}
  {f g : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Euclidean volume is a nonzero prior with log-concave density and integrable Gaussian
damping at every positive rate. -/
theorem prior_volume : Prior (volume : Measure E) := by
  refine ⟨NeZero.ne _, ⟨fun _ => 1, ⟨measurable_const, fun _ => zero_le_one, ?_⟩, ?_⟩, ?_⟩
  · intro x y t ht ht'
    simp
  · simp only [ENNReal.ofReal_one]
    exact withDensity_one.symm
  · intro a ha
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
    positivity

/-- An isotropic log-concave probability measure satisfies `Prior`: it is nonzero, has a
log-concave Lebesgue density and integrates every positive Gaussian damping. -/
theorem prior_of_isotropic (hμ : IsIsotropicLogConcave μ) : Prior μ := by
  have := hμ.1
  refine ⟨NeZero.ne _, hμ.2.1, fun a ha => Integrable.of_bound (by fun_prop) 1 ?_⟩
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))

/-- For a nonzero prior with log-concave density and integrable Gaussian dampings, the
Gaussian tilt with arbitrary linear term and penalty `1/(2h)` has finite mass for `h > 0`. -/
theorem Prior.integrable_tilt (hμ : Prior μ) (hh : 0 < h) (v : E) :
    Integrable (fun x => exp (shellTilt v h⁻¹ x)) μ := by
  refine ((hμ.2.2 (h⁻¹ / 4) (by positivity)).const_mul (exp (h * ‖v‖ ^ 2))).mono'
    (by unfold shellTilt; fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, exp_le_exp, shellTilt]
  have hp := mul_le_mul_of_nonneg_left (real_inner_le_norm v x) hh.le
  field_simp
  nlinarith [sq_nonneg (2 * h * ‖v‖ - ‖x‖)]

/-- If `Prior μ` and `h > 0`, the posterior at each observation `y` is a probability measure. -/
theorem Prior.prob (hμ : Prior μ) (hh : 0 < h) (y : E) :
    IsProbabilityMeasure (posterior μ h y) := by
  have : NeZero μ := ⟨hμ.1⟩
  exact isProbabilityMeasure_tilted (hμ.integrable_tilt hh _)

/-- For every `Prior`, `IsLogConcaveDensity.midpointBound_tilted` gives the posterior
midpoint bound with linear term `h⁻¹ • y` and coefficient `h⁻¹` for all real `h`. -/
theorem Prior.midpoint (hμ : Prior μ) (h : ℝ) (y : E) :
    MidpointBound (posterior μ h y) h⁻¹ := by
  obtain ⟨p, hp, he⟩ := hμ.2.1
  exact hp.midpointBound_tilted he _ _

/-- The unnormalized integral at tilt parameter `v` and noise variance `h`. -/
noncomputable def raw (μ : Measure E) (h : ℝ) (f : E → ℝ) (v : E) : ℝ :=
  ∫ x, exp (shellTilt v h⁻¹ x) * f x ∂μ

/-- For any measure and real `h`, `MeasureTheory.integral_tilted` gives the average as
the weighted integral divided by the mass, with division by zero interpreted as zero. -/
theorem avg_eq_div (μ : Measure E) (h : ℝ) (f : E → ℝ) (y : E) :
    avg μ h f y = raw μ h f (h⁻¹ • y) / raw μ h (fun _ => 1) (h⁻¹ • y) := by
  simp only [avg, posterior, raw, integral_tilted, smul_eq_mul, mul_one, div_mul_eq_mul_div,
    integral_div]

/-- If `Prior μ` and `h > 0`, the unnormalized integral of one is strictly positive at
every tilt parameter `v`. -/
theorem Prior.raw_pos (hμ : Prior μ) (hh : 0 < h) (v : E) :
    0 < raw μ h (fun _ => 1) v := by
  have : NeZero μ := ⟨hμ.1⟩
  simp only [raw, mul_one]
  exact integral_exp_pos (hμ.integrable_tilt hh v)

private theorem tilt_gradient_bound (hh : 0 < h) (v x : E) {R : ℝ} (hv : ‖v‖ ≤ R) :
    exp (shellTilt v h⁻¹ x) * ‖x‖ ≤ exp (h * (R + 1) ^ 2) * exp (-(h⁻¹ / 4) * ‖x‖ ^ 2) := by
  refine (mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right zero_le_one)
    (add_one_le_exp ‖x‖)) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp, shellTilt]
  have hp := mul_le_mul_of_nonneg_left ((real_inner_le_norm v x).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) hh.le
  field_simp
  nlinarith [sq_nonneg (2 * h * (R + 1) - ‖x‖)]

/-- If `Prior μ`, `h > 0` and `f` is bounded and continuous, then `raw μ h f` is C¹ in
the tilt parameter. Its derivative at `v` applied to `w` is the unnormalized integral of
`x ↦ f x * ⟪w, x⟫` at the same tilt. -/
theorem Prior.raw_smooth (hμ : Prior μ) (hh : 0 < h) (hf : Continuous f)
    (hb : ∃ M, ∀ x, ‖f x‖ ≤ M) : ContDiff ℝ 1 (raw μ h f) ∧
    ∀ v w, fderiv ℝ (raw μ h f) v w = raw μ h (fun x => f x * ⟪w, x⟫) v := by
  obtain ⟨M, hM⟩ := hb
  let F (v x : E) := exp (shellTilt v h⁻¹ x) * f x
  let D (v x : E) := F v x • InnerProductSpace.toDual ℝ E x
  have hD (v x) : HasFDerivAt (fun u => F u x) (D v x) v := by
    have hlin : HasFDerivAt (fun u => ⟪u, x⟫) (InnerProductSpace.toDual ℝ E x) v := by
      rw [show (fun u => ⟪u, x⟫) = ⇑(InnerProductSpace.toDual ℝ E x) from
        funext fun u => by rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]]
      exact (InnerProductSpace.toDual ℝ E x).hasFDerivAt
    simpa only [D, F, shellTilt, smul_smul, mul_comm (f x)] using
      ((hlin.sub_const (h⁻¹ * ‖x‖ ^ 2 / 2)).exp.mul_const (f x))
  have hcont : Continuous (Function.uncurry D) := by
    unfold Function.uncurry D F shellTilt
    fun_prop
  have hm (v : E) : AEStronglyMeasurable (D v) μ :=
    (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  let B (v x : E) := M * (exp (h * (‖v‖ + 1 + 1) ^ 2) * exp (-(h⁻¹ / 4) * ‖x‖ ^ 2))
  have hB (v : E) : Integrable (B v) μ :=
    ((hμ.2.2 (h⁻¹ / 4) (by positivity)).const_mul _).const_mul _
  have hbound (v x u : E) (hu : u ∈ Metric.ball v 1) : ‖D u x‖ ≤ B v x := by
    have hv : ‖u‖ ≤ ‖v‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hu
      linarith [norm_sub_norm_le u v]
    rw [show D u x = F u x • InnerProductSpace.toDual ℝ E x from rfl, norm_smul,
      LinearIsometryEquiv.norm_map]
    unfold F B
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_comm _ ‖f x‖, mul_assoc]
    exact mul_le_mul (hM _) (tilt_gradient_bound hh u x hv) (by positivity)
      ((norm_nonneg (f x)).trans (hM x))
  have hi (v) : Integrable (D v) μ := (hB v).mono' (hm v)
    (ae_of_all _ fun x => hbound v x v (Metric.mem_ball_self zero_lt_one))
  have hd (v) : HasFDerivAt (raw μ h f) (∫ x, D v x ∂μ) v := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
      (Metric.ball_mem_nhds v zero_lt_one) (.of_forall fun u => ?_) ?_ (hm v)
      (ae_of_all _ (hbound v)) (hB v) (ae_of_all _ fun x u _ => hD u x)
    · unfold F shellTilt; fun_prop
    · exact (hμ.integrable_tilt hh v).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hM)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun v => (hd v).differentiableAt, ?_⟩, ?_⟩
  · rw [show fderiv ℝ (raw μ h f) = fun v => ∫ x, D v x ∂μ from funext fun v => (hd v).fderiv]
    refine continuous_iff_continuousAt.mpr fun v => continuousAt_of_dominated (F := D)
      (.of_forall hm) ?_ (hB v) (ae_of_all _ fun x => ?_)
    · filter_upwards [Metric.ball_mem_nhds v zero_lt_one] with u hu
      exact ae_of_all _ fun x => hbound v x u hu
    · exact (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt
  · intro v w
    rw [(hd v).fderiv, ContinuousLinearMap.integral_apply (hi v)]
    simp only [D, F, raw, smul_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, mul_assoc, real_inner_comm w]

/-- If `Prior μ`, `h > 0` and `f` is bounded and continuous, the posterior average of `f`
is C¹ as a function of the observation. -/
theorem Prior.smooth_avg (hμ : Prior μ) (hh : 0 < h) (hf : Continuous f)
    (hb : ∃ M, ∀ x, ‖f x‖ ≤ M) : ContDiff ℝ 1 (avg μ h f) := by
  have hf' := (hμ.raw_smooth hh hf hb).1
  have h1 := (hμ.raw_smooth hh (f := fun _ => 1) continuous_const ⟨1, by simp⟩).1
  have hv : ContDiff ℝ 1 (fun y : E => h⁻¹ • y) := by fun_prop
  rw [show avg μ h f = fun y => raw μ h f (h⁻¹ • y) / raw μ h (fun _ => 1) (h⁻¹ • y)
    from funext (avg_eq_div _ _ _)]
  exact (hf'.comp hv).div (h1.comp hv) (fun y => (hμ.raw_pos hh (h⁻¹ • y)).ne')

open MathlibExt.Analysis.PDE.HeatKernel MathlibExt.Analysis.PDE.GaussianSmoothing

private lemma weighted_eq (μ : Measure E) (h : ℝ) (f : E → ℝ) (y : E) :
    (∫ x, heatKernel E (h / 2) (x - y) * f x ∂μ) =
      heatKernel E (h / 2) y * raw μ h f (h⁻¹ • y) := by
  unfold raw
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [← mul_assoc]
  congr 1
  unfold heatKernel shellTilt
  rw [mul_assoc _ (exp _) (exp _), ← exp_add, real_inner_smul_left, norm_sub_sq_real,
    real_inner_comm y]
  congr 2
  ring

private lemma weighted_avg (hμ : Prior μ) (hh : 0 < h) (f : E → ℝ) (y : E) :
    (∫ x, heatKernel E (h / 2) (x - y) * f x ∂μ) =
      (∫ x, heatKernel E (h / 2) (x - y) ∂μ) * avg μ h f y := by
  have he := weighted_eq μ h (fun _ => 1) y
  simp only [mul_one] at he
  rw [weighted_eq, he, avg_eq_div, mul_assoc,
    mul_div_cancel₀ _ (hμ.raw_pos hh (h⁻¹ • y)).ne']

private lemma avg_volume (hh : 0 < h) (f : E → ℝ) (x : E) :
    avg volume h f x = ∫ y, heatKernel E (h / 2) (x - y) * f y := by
  have hn : (∫ y, heatKernel E (h / 2) (y - x)) = 1 := by
    rw [integral_sub_right_eq_self, integral_heatKernel (by positivity)]
  have hw := weighted_avg prior_volume hh f x
  rw [hn, one_mul] at hw
  rw [← hw]
  simp only [heatKernel, norm_sub_rev x]

private theorem swap_avg [IsProbabilityMeasure μ] (hh : 0 < h)
    (hf : Continuous f) (hb : ∃ M, ∀ x, ‖f x‖ ≤ M)
    (hg : Continuous g) (hc : ∃ M, ∀ x, ‖g x‖ ≤ M) :
    (∫ x, f x * avg volume h g x ∂μ) =
      ∫ y, (∫ x, heatKernel E (h / 2) (x - y) * f x ∂μ) * g y := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨N, hN⟩ := hc
  let k := heatKernel E (h / 2)
  have hk : Continuous k := by unfold k heatKernel; fun_prop
  have hi : Integrable (fun p : E × E => k (p.1 - p.2)) (μ.prod volume) := by
    refine (integrable_prod_iff (by fun_prop)).mpr ⟨ae_of_all _ fun x =>
      (integrable_heatKernel (by positivity : 0 < h / 2)).comp_sub_left x, ?_⟩
    simp only [k, Real.norm_eq_abs, abs_of_pos (heatKernel_pos (by positivity : 0 < h / 2) _),
      integral_sub_left_eq_self, integral_heatKernel (by positivity : 0 < h / 2)]
    exact integrable_const _
  have hi' : Integrable (fun p : E × E => k (p.1 - p.2) * f p.1 * g p.2) (μ.prod volume) :=
    (hi.mul_bdd (by fun_prop) (ae_of_all _ fun p => hM p.1)).mul_bdd
      (by fun_prop) (ae_of_all _ fun p => hN p.2)
  calc
    _ = ∫ x, ∫ y, k (x - y) * f x * g y ∂volume ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [avg_volume hh, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => by dsimp only [k]; ring)
    _ = ∫ y, ∫ x, k (x - y) * f x * g y ∂μ := integral_integral_swap hi'
    _ = _ := by simp only [integral_mul_const, k]

/-- Let `μ` be a probability measure satisfying `Prior μ`, let `h > 0`, and let `f` and `g`
be bounded and continuous. Writing `G` for `avg volume h`, the integral of `f * G g` against
`μ` equals the integral of `G (avg μ h f * g)` against `μ`. -/
theorem adjoint [IsProbabilityMeasure μ] (hμ : Prior μ) (hh : 0 < h)
    (hf : Continuous f) (hb : ∃ M, ∀ x, ‖f x‖ ≤ M)
    (hg : Continuous g) (hc : ∃ M, ∀ x, ‖g x‖ ≤ M) :
    (∫ x, f x * avg volume h g x ∂μ) =
      ∫ x, avg volume h (fun y => avg μ h f y * g y) x ∂μ := by
  have hav := (hμ.smooth_avg hh hf hb).continuous
  have hbd : ∃ M, ∀ y, ‖avg μ h f y * g y‖ ≤ M := by
    obtain ⟨M, hM⟩ := hb
    obtain ⟨N, hN⟩ := hc
    refine ⟨M * N, fun y => ?_⟩
    have := hμ.prob hh y
    have ha : ‖avg μ h f y‖ ≤ M := by
      simpa [avg] using norm_integral_le_of_norm_le_const
        (μ := posterior μ h y) (ae_of_all _ hM)
    rw [norm_mul]
    exact mul_le_mul ha (hN _) (norm_nonneg _) ((norm_nonneg _).trans ha)
  have hsw := swap_avg (μ := μ) hh (f := fun _ => 1) continuous_const ⟨1, by simp⟩
    (g := fun y => avg μ h f y * g y) (hav.mul hg) hbd
  simp only [mul_one, one_mul] at hsw
  rw [swap_avg hh hf hb hg hc, hsw]
  simp only [weighted_avg hμ hh f, mul_assoc]

/-- For bounded continuous `f` and each `x`, the Gaussian average `avg volume h f x` tends
to `f x` as `h` decreases to zero through positive values. -/
theorem tendsto_gaussian_avg (hf : Continuous f) (hb : ∃ M, ∀ x, ‖f x‖ ≤ M) (x : E) :
    Tendsto (fun h => avg volume h f x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨M, hM⟩ := hb
  have hc : Continuous (fun s : ℝ => heat s f x) :=
    (continuous_heat hf hM).comp (show Continuous (fun s : ℝ => (s, x)) by fun_prop)
  have ht : Tendsto (fun h => heat h f x) (𝓝[>] 0) (𝓝 (f x)) := by
    simpa only [Function.comp_apply, heat_zero] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  rw [avg_volume hp]
  have hs := integral_sub_left_eq_self (fun z => heatKernel E (h / 2) z * f (x - z)) volume x
  simp only [sub_sub_cancel] at hs
  rw [hs, integral_heatKernel_mul_sub (by positivity) hf, mul_div_cancel₀ _ two_ne_zero]

end MathlibExt.Probability.KLS.Reverse
