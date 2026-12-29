/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSReverse.Conditional
import MathlibExt.Probability.Moments.CorrelationCauchySchwarz
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Gradient bounds for conditional averages
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ProbabilityTheory RealInnerProductSpace

@[expose] public section
namespace MathlibExt.Probability.KLS.Reverse

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {h c : ℝ}
  {f g : EuclideanSpace ℝ (Fin n) → ℝ}

/-- C¹ functions with bounded derivative and values in the closed unit interval. -/
def Test (f : E → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ ∃ L, ∀ x, ‖fderiv ℝ f x‖ ≤ L

/-- Every function satisfying `Test` has norm at most one at each point. -/
theorem Test.bound (hf : Test f) (x : E) : ‖f x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.2.1 x).1]
  exact (hf.2.1 x).2

/-- A `Test` belongs to `L²` for every finite measure by `MeasureTheory.MemLp.of_bound`
with bound one. -/
theorem Test.memLp (hf : Test f) (μ : Measure E) [IsFiniteMeasure μ] : MemLp f 2 μ :=
  MemLp.of_bound hf.1.continuous.aestronglyMeasurable 1 (ae_of_all _ hf.bound)

/-- On a finite measure, the squared covariance of two square-integrable functions is at most
the product of their variances by `CDIS.cauchy_schwarz` applied to their centered versions. -/
theorem cov_sq_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) [IsFiniteMeasure μ] :
    cov[f, g; μ] ^ 2 ≤ Var[f; μ] * Var[g; μ] := by
  have h := CDIS.cauchy_schwarz (hf.sub (memLp_const (∫ x, f x ∂μ)))
    (hg.sub (memLp_const (∫ x, g x ∂μ)))
  rw [← sq_abs, ← Real.le_sqrt (abs_nonneg _) (mul_nonneg (variance_nonneg _ _)
    (variance_nonneg _ _)), variance_eq_integral hf.aemeasurable,
    variance_eq_integral hg.aemeasurable]
  exact h.1.trans h.2.1

open MathlibExt.Probability.ThinShell in
private theorem linear_moments (hμ : Prior μ) (hh : 0 < h) (y v : E) :
    MemLp (fun x => ⟪v, x⟫) 2 (posterior μ h y) ∧
    ∀ s : ℝ, Integrable (fun x => exp (s * ⟪v, x⟫)) (posterior μ h y) := by
  have he (s : ℝ) : Integrable (fun x => exp (s * ⟪v, x⟫)) (posterior μ h y) := by
    rw [posterior, integrable_tilted_iff (hμ.integrable_tilt hh _)]
    have hi := hμ.integrable_tilt hh (h⁻¹ • y + s • v)
    refine hi.congr (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, ← exp_add, shellTilt, inner_add_left, real_inner_smul_left]
    congr 1
    ring
  refine ⟨?_, he⟩
  have hm : 0 ∈ interior (integrableExpSet (fun x => ⟪v, x⟫) (posterior μ h y)) :=
    mem_interior_iff_mem_nhds.mpr (Filter.Eventually.of_forall he)
  simpa using memLp_of_mem_interior_integrableExpSet hm 2

private theorem Prior.avg_derivative (hμ : Prior μ) (hh : 0 < h) (hf : Test f) :
    ContDiff ℝ 1 (avg μ h f) ∧ ∀ y v, h * fderiv ℝ (avg μ h f) y v =
      cov[f, fun x => ⟪v, x⟫; posterior μ h y] := by
  have hc := hμ.smooth_avg hh hf.1.continuous ⟨1, hf.bound⟩
  refine ⟨hc, ?_⟩
  intro y v
  have := hμ.prob hh y
  let p (s : ℝ) := y + s • v
  have hp : HasDerivAt p v 0 := by
    simpa only [one_smul, p] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y)
  have hp' : HasDerivAt (fun s => h⁻¹ • p s) (h⁻¹ • v) 0 := hp.const_smul h⁻¹
  have hraw (g : E → ℝ) (hg : Continuous g) (hb : ∃ M, ∀ x, ‖g x‖ ≤ M) :
      HasDerivAt (fun s => raw μ h g (h⁻¹ • p s))
        (h⁻¹ * raw μ h (fun x => g x * ⟪v, x⟫) (h⁻¹ • y)) 0 := by
    obtain ⟨hd, he⟩ := hμ.raw_smooth hh hg hb
    have ht := (hd.differentiable_one (h⁻¹ • p 0)).hasFDerivAt.comp_hasDerivAt 0 hp'
    rw [map_smul, smul_eq_mul, he, show p 0 = y by simp [p]] at ht
    exact ht
  have ha := (hc.differentiable_one (p 0)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hd := (hraw f hf.1.continuous ⟨1, hf.bound⟩).div
    (hraw (fun _ => 1) continuous_const ⟨1, by simp⟩) (hμ.raw_pos hh _).ne'
  have he : (avg μ h f ∘ p) = (fun s => raw μ h f (h⁻¹ • p s)) /
      (fun s => raw μ h (fun _ => 1) (h⁻¹ • p s)) := funext fun s => avg_eq_div _ _ _ _
  rw [he, show p 0 = y by simp [p]] at ha
  have hd' := ha.unique hd
  simp only [show p 0 = y by simp [p], one_mul] at hd'
  rw [hd', covariance_eq_sub (hf.memLp _) (linear_moments hμ hh y v).1]
  change _ = avg μ h (fun x => f x * ⟪v, x⟫) y - avg μ h f y * avg μ h (fun x => ⟪v, x⟫) y
  rw [avg_eq_div, avg_eq_div, avg_eq_div]
  have hz := (hμ.raw_pos hh (h⁻¹ • y)).ne'
  field_simp

/-- If `Prior μ`, `h > 0` and `Test f`, the posterior variance of `f` at `y` is at least
`h` times the squared norm of the derivative of `avg μ h f` at `y` and at most `h` times
the posterior average at `y` of the squared derivative norm of `f`. -/
theorem Prior.avg_variance (hμ : Prior μ) (hh : 0 < h) (hf : Test f) (y : E) :
    h * ‖fderiv ℝ (avg μ h f) y‖ ^ 2 ≤ Var[f; posterior μ h y] ∧
    Var[f; posterior μ h y] ≤ h * avg μ h (fun x => ‖fderiv ℝ f x‖ ^ 2) y := by
  let σ := posterior μ h y
  have hσ : IsProbabilityMeasure σ := hμ.prob hh y
  have hm := hμ.midpoint h y
  have hl (v : E) (hv : ‖v‖ = 1) : Var[fun x => ⟪v, x⟫; σ] ≤ h := by
    obtain ⟨h₂, he⟩ := linear_moments hμ hh y v
    let a := InnerProductSpace.toDual ℝ E v
    have ha : ∀ x, ‖fderiv ℝ (fun z => ⟪v, z⟫) x‖ = 1 := by
      intro x
      have hr : (fun z => ⟪v, z⟫) = ⇑a := funext fun u => by
        rw [show a = InnerProductSpace.toDual ℝ E v by rfl, InnerProductSpace.toDual_apply_apply]
      rw [hr, a.fderiv, LinearIsometryEquiv.norm_map, hv]
    have hlin : ContDiff ℝ 1 (fun x => ⟪v, x⟫) := by
      rw [show (fun x => ⟪v, x⟫) = ⇑a from funext fun u => by
        rw [show a = InnerProductSpace.toDual ℝ E v by rfl, InnerProductSpace.toDual_apply_apply]]
      exact a.contDiff
    have hp := variance_le_of_midpoint hm hh hlin h₂ ⟨1, fun x => (ha x).le⟩ he
    simpa only [ha, one_pow, integral_const, probReal_univ, one_smul, mul_one] using hp
  constructor
  · have hv := variance_nonneg f σ
    have hb : ‖fderiv ℝ (avg μ h f) y‖ ≤ √(Var[f; σ] / h) := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (sqrt_nonneg _) fun v hv' => ?_
      rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _), sq_abs,
        sq_sqrt (div_nonneg hv hh.le), le_div_iff₀ hh]
      have ht := cov_sq_le (hf.memLp σ) (linear_moments hμ hh y v).1
      rw [← (hμ.avg_derivative hh hf).2, mul_pow] at ht
      have hr := ht.trans (mul_le_mul_of_nonneg_left (hl v hv') hv)
      apply le_of_mul_le_mul_right _ hh
      linarith
    have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [sq_sqrt (div_nonneg hv hh.le), le_div_iff₀ hh, mul_comm] at hs
    exact hs
  · refine variance_le_of_midpoint hm hh hf.1 (hf.memLp σ) hf.2.2 (fun t => ?_)
    have hc := hf.1.continuous
    refine Integrable.of_bound (by fun_prop) (exp |t|) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (hf.bound x)

private theorem Prior.avg_Icc (hμ : Prior μ) (hh : 0 < h)
    (hI : ∀ x, f x ∈ Icc (0 : ℝ) 1) (y : E) : avg μ h f y ∈ Icc (0 : ℝ) 1 := by
  have := hμ.prob hh y
  refine ⟨integral_nonneg (fun x => (hI x).1), ?_⟩
  simpa [avg] using integral_mono_of_nonneg (ae_of_all _ fun x => (hI x).1)
    (integrable_const (μ := posterior μ h y) (1 : ℝ)) (ae_of_all _ fun x => (hI x).2)

/-- For `Prior μ` and `h > 0`, posterior averaging preserves the class of C¹ functions
with values in `[0, 1]` and bounded derivative. -/
theorem Test.avg (hf : Test f) (hμ : Prior μ) (hh : 0 < h) : Test (avg μ h f) := by
  refine ⟨(hμ.avg_derivative hh hf).1, hμ.avg_Icc hh hf.2.1, √(1 / h), fun y => ?_⟩
  have := hμ.prob hh y
  have hv := variance_le_sq_of_bounded (μ := posterior μ h y) (ae_of_all _ hf.2.1)
    hf.1.continuous.measurable.aemeasurable
  rw [← sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _), sq_sqrt (by positivity), le_div_iff₀ hh]
  linarith [(hμ.avg_variance hh hf y).1]

open Filter
open scoped Topology Convolution ContDiff

/-- The norm bound for a function is preserved by convolution with a normalized bump. -/
theorem norm_mollify_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : ContDiffBump (0 : E)) {g : E → V} {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (x : E) :
    ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ≤ M := by
  rw [convolution_def]
  have hi := (φ.integrable_normed (μ := volume)).mul_const M
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun y => ?_)).trans_eq ?_
  · simp only [ContinuousLinearMap.lsmul_apply,
      norm_smul_of_nonneg (φ.nonneg_normed (μ := volume) _)]
    exact mul_le_mul_of_nonneg_left (hM _) (φ.nonneg_normed (μ := volume) _)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

private theorem fderiv_mollify (φ : ContDiffBump (0 : E)) (hf : Test f) (x : E) :
    fderiv ℝ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ f) x := by
  obtain ⟨M, hM⟩ := hf.2.2
  let F (x y : E) := φ.normed volume y • f (x - y)
  let D (x y : E) := φ.normed volume y • fderiv ℝ f (x - y)
  have hc := hf.1.continuous
  have hd := hf.1.continuous_fderiv one_ne_zero
  have hb := φ.continuous_normed (μ := volume)
  have hi : Integrable (F x) volume := by
    exact ((φ.integrable_normed (μ := volume)).mul_bdd
      (g := fun y => f (x - y)) (by fun_prop) (ae_of_all _ fun y => hf.bound (x - y)))
  have hdiff (u y : E) : HasFDerivAt (fun z => F z y) (D u y) u := by
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) u).sub_const y
    have hc' := (hf.1.differentiable_one (u - y)).hasFDerivAt.comp u hsub
    exact hc'.const_smul (φ.normed volume y)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
    (x₀ := x) univ_mem (.of_forall fun z => by unfold F; fun_prop) hi
    (by unfold D; fun_prop) (ae_of_all _ fun y z _ => by
      unfold D
      have hn := φ.nonneg_normed (μ := volume) y
      exact (norm_smul_le (φ.normed volume y) (fderiv ℝ f (z - y))).trans
        ((mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)).trans_eq
          (by rw [Real.norm_of_nonneg hn])))
    ((φ.integrable_normed (μ := volume)).mul_const M) (ae_of_all _ fun y z _ => hdiff z y)
  exact h.fderiv

private theorem smooth_bound [IsProbabilityMeasure μ] (hg : ContDiff ℝ ∞ g)
    (hg₁ : ∀ x, ‖g x‖ ≤ 1) {L : ℝ} (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ L) (hc : 0 < c)
    (hp : IsSmoothPoincareBound μ (ENNReal.ofReal c)) :
    Var[g; μ] ≤ c * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ := by
  have hi : MemLp g 2 μ := MemLp.of_bound hg.continuous.aestronglyMeasurable 1 (ae_of_all _ hg₁)
  have hd : MemLp (fun x => ‖fderiv ℝ g x‖) 2 μ := MemLp.of_bound
    (hg.continuous_fderiv (by simp)).norm.aestronglyMeasurable L
    (ae_of_all _ fun x => by rw [norm_norm]; exact hb x)
  have h := hp g hg (hi.integrable (by norm_num)) hi.integrable_sq hd.integrable_sq
  have hci : Integrable (fun x => (g x - ∫ y, g y ∂μ) ^ 2) μ :=
    (hi.sub (memLp_const (∫ y, g y ∂μ))).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hci (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hd.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul hc.le, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hc.le (integral_nonneg fun _ => sq_nonneg _))] at h
  rw [variance_eq_integral hi.aemeasurable]
  exact h

/-- A positive smooth Poincaré bound for a probability measure applies also to C¹ functions
with values in `[0, 1]` and bounded derivative, by approximation with normalized bumps. -/
theorem Test.poincare [IsProbabilityMeasure μ] (hf : Test f) (hc : 0 < c)
    (hp : IsSmoothPoincareBound μ (ENNReal.ofReal c)) :
    Var[f; μ] ≤ c * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  obtain ⟨L, hL⟩ := hf.2.2
  let r (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hr (k) : 0 < r k := by unfold r; positivity
  let φ (k : ℕ) : ContDiffBump (0 : E) := ⟨r k / 2, r k, half_pos (hr k), half_lt_self (hr k)⟩
  let u (k : ℕ) := (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hr' : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (k) : ContDiff ℝ ∞ (u k) :=
    (φ k).hasCompactSupport_normed.contDiff_convolution_left _ (φ k).contDiff_normed
      (hf.1.continuous.locallyIntegrable (μ := volume))
  have hb (k x) : ‖u k x‖ ≤ 1 := norm_mollify_le (φ k) hf.bound x
  have hd (k x) : ‖fderiv ℝ (u k) x‖ ≤ L := by
    unfold u
    rw [fderiv_mollify _ hf]
    exact norm_mollify_le (φ k) hL x
  have ht (x) : Tendsto (fun k => u k x) atTop (𝓝 (f x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hr' hf.1.continuous x
  have ht' (x) : Tendsto (fun k => fderiv ℝ (u k) x) atTop (𝓝 (fderiv ℝ f x)) := by
    simp only [u, fderiv_mollify _ hf]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hr'
      (hf.1.continuous_fderiv one_ne_zero) x
  have hi : Tendsto (fun k => ∫ x, u k x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (hs k).continuous.aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ (hb k)) (ae_of_all _ ht)
  have hi₂ : Tendsto (fun k => ∫ x, u k x ^ 2 ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1 ^ 2)
      (fun k => ((hs k).continuous.pow 2).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (ht x).pow 2)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb k x) 2
  have hE : Tendsto (fun k => ∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => L ^ 2)
      (fun k => (((hs k).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => (ht' x).norm.pow 2)
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hd k x) 2
  rw [variance_eq_sub (hf.memLp μ)]
  refine le_of_tendsto_of_tendsto' (hi₂.sub (hi.pow 2)) (hE.const_mul c) fun k => ?_
  have huk : MemLp (u k) 2 μ := MemLp.of_bound (hs k).continuous.aestronglyMeasurable 1
    (ae_of_all _ (hb k))
  have hk := smooth_bound (hs k) (hb k) (hd k) hc hp
  rw [variance_eq_sub huk] at hk
  exact hk

end MathlibExt.Probability.KLS.Reverse
