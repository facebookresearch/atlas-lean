/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RegularExponentialFamily
public import MathlibExt.Probability.SubExponential
import Mathlib.Analysis.Convex.Deriv

/-!
# Curvature and noise of a regular exponential family on a compact interval

For a regular exponential family with log-partition function `A`, on a compact interval inside
the natural parameter domain: the Bregman divergence of `A` is bounded below by a positive
multiple of the squared distance, and the centred sufficient statistic `y - A'(θ)` under the law
with natural parameter `θ` is sub-exponential with parameters uniform in `θ`. The curvature bound
does not follow from strict convexity of `A` alone; it comes from the normalization of the family:
`A''(θ)` is the variance of `y` under the law with natural parameter `θ`, which is positive since
the base measure is not a point mass (otherwise `A` would be affine).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
open Filter Topology

namespace MathlibExt.Probability.RegularExpFamily

variable (F : RegularExpFamily)

/-- A lower bound `c ≤ f''` on `[p, q]` bounds the Bregman divergence of `f` on `[p, q]` below by
`c / 2 * (x - y) ^ 2`: the function `f - c z ^ 2 / 2` is convex on `[p, q]`, so it lies above its
tangent line at `y`. -/
private lemma bregman_ge_of_le_deriv2 {f f' f'' : ℝ → ℝ} {p q c : ℝ}
    (hf : ∀ x ∈ Icc p q, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Icc p q, HasDerivAt f' (f'' x) x)
    (hc : ∀ x ∈ Icc p q, c ≤ f'' x) {x y : ℝ} (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) :
    c / 2 * (x - y) ^ 2 ≤ f x - f y - f' y * (x - y) := by
  have hg : ∀ z ∈ Icc p q, HasDerivAt (fun z => f z - c / 2 * z ^ 2) (f' z - c * z) z := by
    intro z hz
    convert (hf z hz).sub ((hasDerivAt_pow 2 z).const_mul (c / 2)) using 1
    norm_num
    ring
  have hg' : ∀ z ∈ Icc p q, HasDerivAt (fun z => f' z - c * z) (f'' z - c) z := by
    intro z hz
    have h := (hf' z hz).sub ((hasDerivAt_id' z).const_mul c)
    rwa [mul_one] at h
  have hconv : ConvexOn ℝ (Icc p q) fun z => f z - c / 2 * z ^ 2 :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc p q)
      (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hg z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz => (hg' z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz => sub_nonneg.mpr (hc z (interior_subset hz)))
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have h := hconv.slope_le_of_hasDerivAt hx hy hxy (hg y hy)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxy)] at h
    linarith
  · simp
  · have h := hconv.le_slope_of_hasDerivAt hy hx hxy (hg y hy)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at h
    linarith

/-! ### Derivatives of the log-partition function -/

/-- Near `0`, the shifts `θ + t` of a point `θ` of the domain stay in the domain. -/
private lemma eventually_add_mem {θ : ℝ} (hθ : θ ∈ F.domain) :
    ∀ᶠ t in 𝓝 (0 : ℝ), θ + t ∈ F.domain :=
  ((continuous_const_add θ).tendsto' 0 θ (add_zero θ)).eventually_mem
    (F.isOpen_domain.mem_nhds hθ)

private lemma hasDerivAt_logPartition {θ : ℝ} (hθ : θ ∈ F.domain) :
    HasDerivAt F.logPartition (deriv F.logPartition θ) θ :=
  ((F.contDiffOn_logPartition.differentiableOn (by norm_num)).differentiableAt
    (F.isOpen_domain.mem_nhds hθ)).hasDerivAt

private lemma contDiffOn_deriv_logPartition :
    ContDiffOn ℝ 2 (deriv F.logPartition) F.domain :=
  F.contDiffOn_logPartition.deriv_of_isOpen F.isOpen_domain (by norm_num)

private lemma hasDerivAt_deriv_logPartition {θ : ℝ} (hθ : θ ∈ F.domain) :
    HasDerivAt (deriv F.logPartition) (deriv (deriv F.logPartition) θ) θ :=
  ((F.contDiffOn_deriv_logPartition.differentiableOn (by norm_num)).differentiableAt
    (F.isOpen_domain.mem_nhds hθ)).hasDerivAt

private lemma continuousOn_deriv_deriv_logPartition :
    ContinuousOn (deriv (deriv F.logPartition)) F.domain :=
  F.contDiffOn_deriv_logPartition.continuousOn_deriv_of_isOpen F.isOpen_domain (by norm_num)

/-! ### The moment generating function of a law of the family -/

private lemma measurable_density (θ : ℝ) :
    Measurable fun y => ENNReal.ofReal (exp (F.logLik y θ)) :=
  ((measurable_id.mul_const θ).sub_const _).exp.ennreal_ofReal

/-- The normalization at `θ + t` gives `∫⁻ exp (t y) d(law θ) = exp (A(θ + t) - A(θ))`. -/
private lemma lintegral_exp_mul_law {θ t : ℝ} (ht : θ + t ∈ F.domain) :
    ∫⁻ y, ENNReal.ofReal (exp (t * y)) ∂(F.law θ) =
      ENNReal.ofReal (exp (F.logPartition (θ + t) - F.logPartition θ)) := by
  have h : ∀ y : ℝ, ENNReal.ofReal (exp (F.logLik y θ)) * ENNReal.ofReal (exp (t * y)) =
      ENNReal.ofReal (exp (F.logPartition (θ + t) - F.logPartition θ)) *
        ENNReal.ofReal (exp (y * (θ + t) - F.logPartition (θ + t))) := fun y => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
      ← exp_add, logLik]
    congr 2
    ring
  rw [law, lintegral_withDensity_eq_lintegral_mul _ (F.measurable_density θ)
    (by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (exp (t * y)))]
  simp only [Pi.mul_apply, h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, F.lintegral_exp_eq_one _ ht, mul_one]

private lemma integrable_exp_mul_law_of_mem {θ t : ℝ} (ht : θ + t ∈ F.domain) :
    Integrable (fun y => exp (t * y)) (F.law θ) := by
  refine ⟨(by fun_prop : Continuous fun y : ℝ => exp (t * y)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (exp_pos _).le),
    F.lintegral_exp_mul_law ht]
  exact ENNReal.ofReal_lt_top

private lemma integral_exp_mul_law {θ t : ℝ} (ht : θ + t ∈ F.domain) :
    ∫ y, exp (t * y) ∂(F.law θ) = exp (F.logPartition (θ + t) - F.logPartition θ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (exp_pos _).le)
      (F.integrable_exp_mul_law_of_mem ht).aestronglyMeasurable, F.lintegral_exp_mul_law ht,
    ENNReal.toReal_ofReal (exp_pos _).le]

private lemma zero_mem_interior_integrableExpSet {θ : ℝ} (hθ : θ ∈ F.domain) :
    (0 : ℝ) ∈ interior (integrableExpSet id (F.law θ)) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [F.eventually_add_mem hθ] with t ht
  exact F.integrable_exp_mul_law_of_mem ht

/-- Near `0`, the cumulant generating function of the law with natural parameter `θ` is
`t ↦ A(θ + t) - A(θ)`. -/
private lemma cgf_law_eventuallyEq {θ : ℝ} (hθ : θ ∈ F.domain) :
    cgf id (F.law θ) =ᶠ[𝓝 0] fun t => F.logPartition (θ + t) - F.logPartition θ := by
  filter_upwards [F.eventually_add_mem hθ] with t ht
  simp only [cgf, mgf, id_eq]
  rw [F.integral_exp_mul_law ht, log_exp]

/-- The law with natural parameter `θ` has mean `A'(θ)`. -/
private lemma integral_id_law {θ : ℝ} (hθ : θ ∈ F.domain) :
    ∫ y, y ∂(F.law θ) = deriv F.logPartition θ := by
  have := F.isProbabilityMeasure_law hθ
  have h := deriv_cgf_zero (F.zero_mem_interior_integrableExpSet hθ)
  rw [(F.cgf_law_eventuallyEq hθ).deriv_eq, deriv_sub_const, deriv_comp_const_add, add_zero,
    probReal_univ, div_one] at h
  exact h.symm

/-- The law with natural parameter `θ` has variance `A''(θ)`. -/
private lemma deriv_deriv_eq_integral {θ : ℝ} (hθ : θ ∈ F.domain) :
    deriv (deriv F.logPartition) θ = ∫ y, (y - deriv F.logPartition θ) ^ 2 ∂(F.law θ) := by
  have := F.isProbabilityMeasure_law hθ
  have hd : deriv (fun t => F.logPartition (θ + t) - F.logPartition θ) =
      fun t => deriv F.logPartition (θ + t) := by
    funext t
    rw [deriv_sub_const, deriv_comp_const_add]
  have h1 : deriv (cgf id (F.law θ)) 0 = deriv F.logPartition θ := by
    rw [(F.cgf_law_eventuallyEq hθ).deriv_eq, deriv_sub_const, deriv_comp_const_add, add_zero]
  have h2 : iteratedDeriv 2 (cgf id (F.law θ)) 0 = deriv (deriv F.logPartition) θ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, (F.cgf_law_eventuallyEq hθ).deriv.deriv_eq, hd,
      deriv_comp_const_add, add_zero]
  have h := iteratedDeriv_two_cgf_eq_integral (F.zero_mem_interior_integrableExpSet hθ)
  rw [h2, h1, mgf_zero, div_one] at h
  simpa using h

/-- `A''` is positive on the domain. If `A''(θ) = 0`, then `y = A'(θ)` almost surely under the
law with natural parameter `θ`, hence under every law of the family, since all of them are
equivalent to the base measure; then `A'` is constant on the domain, which contradicts its strict
monotonicity. -/
private lemma deriv_deriv_pos {θ : ℝ} (hθ : θ ∈ F.domain) :
    0 < deriv (deriv F.logPartition) θ := by
  have := F.isProbabilityMeasure_law hθ
  have hX : MemLp id 2 (F.law θ) := by
    simpa using memLp_of_mem_interior_integrableExpSet (F.zero_mem_interior_integrableExpSet hθ) 2
  have hint : Integrable (fun y => (y - deriv F.logPartition θ) ^ 2) (F.law θ) :=
    (hX.sub (memLp_const _)).integrable_sq
  rw [F.deriv_deriv_eq_integral hθ]
  refine (integral_nonneg fun y => sq_nonneg _).lt_of_ne fun h0 => ?_
  rw [eq_comm, integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) hint] at h0
  have hconst : ∀ᵐ y ∂(F.law θ), y = deriv F.logPartition θ := by
    filter_upwards [h0] with y hy
    simpa [sub_eq_zero] using hy
  have key : ∀ θ' ∈ F.domain, deriv F.logPartition θ' = deriv F.logPartition θ := by
    intro θ' hθ'
    have := F.isProbabilityMeasure_law hθ'
    have hac : F.law θ' ≪ F.law θ :=
      (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous'
        (F.measurable_density θ).aemeasurable
        (ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'))
    rw [← F.integral_id_law hθ', integral_congr_ae (hac.ae_le hconst)]
    simp
  obtain ⟨t, ht, htθ⟩ := (F.eventually_add_mem hθ).exists_gt
  have hlt := F.strictMonoOn_deriv_logPartition hθ htθ (by linarith)
  rw [key _ htθ] at hlt
  exact lt_irrefl _ hlt

theorem exists_bregman_lower_bound {a b : ℝ} (hab : Icc a b ⊆ F.domain) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ θ₁ ∈ Icc a b, ∀ θ₂ ∈ Icc a b,
      κ / 2 * (θ₁ - θ₂) ^ 2 ≤
        F.logPartition θ₁ - F.logPartition θ₂ - deriv F.logPartition θ₂ * (θ₁ - θ₂) := by
  rcases (Icc a b).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun θ₁ hθ₁ => by simp [h] at hθ₁⟩
  -- `κ` is the minimum of `A''` over `[a, b]`.
  obtain ⟨θ₀, hθ₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn h (F.continuousOn_deriv_deriv_logPartition.mono hab)
  exact ⟨_, F.deriv_deriv_pos (hab hθ₀), fun θ₁ hθ₁ θ₂ hθ₂ =>
    bregman_ge_of_le_deriv2 (fun x hx => F.hasDerivAt_logPartition (hab hx))
      (fun x hx => F.hasDerivAt_deriv_logPartition (hab hx)) (isMinOn_iff.mp hmin) hθ₁ hθ₂⟩

private theorem integral_exp_mul_sub_deriv_law {θ t : ℝ} (ht : θ + t ∈ F.domain) :
    ∫ y, exp (t * (y - deriv F.logPartition θ)) ∂(F.law θ) =
      exp (F.logPartition (θ + t) - F.logPartition θ - t * deriv F.logPartition θ) := by
  have h : ∀ y : ℝ, exp (t * (y - deriv F.logPartition θ)) =
      exp (-(t * deriv F.logPartition θ)) * exp (t * y) := fun y => by
    rw [← exp_add]
    ring_nf
  simp_rw [h]
  rw [integral_const_mul, F.integral_exp_mul_law ht, ← exp_add]
  ring_nf

theorem integral_sub_deriv_law {θ : ℝ} (hθ : θ ∈ F.domain) :
    ∫ y, (y - deriv F.logPartition θ) ∂(F.law θ) = 0 := by
  have := F.isProbabilityMeasure_law hθ
  have hint : Integrable (fun y => y) (F.law θ) :=
    integrable_of_mem_interior_integrableExpSet (F.zero_mem_interior_integrableExpSet hθ)
  rw [integral_sub hint (integrable_const _), F.integral_id_law hθ]
  simp

theorem exists_hasSubexponentialMGF_sub_deriv {a b ε : ℝ} (hε : 0 < ε)
    (hab : Icc (a - ε) (b + ε) ⊆ F.domain) :
    ∃ ν α : ℝ≥0, ∀ θ ∈ Icc a b,
      HasSubexponentialMGF (fun y => y - deriv F.logPartition θ) ν α (F.law θ) := by
  -- `ν ^ 2` bounds `A''` on `[a - ε, b + ε]`, and `α = 1 / ε`.
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (F.continuousOn_deriv_deriv_logPartition.mono hab)
  have hc : ∀ x ∈ Icc (a - ε) (b + ε), -max C 0 ≤ -deriv (deriv F.logPartition) x := by
    intro x hx
    have h := hC x hx
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self (deriv (deriv F.logPartition) x), le_max_left C 0]
  have hν : ((NNReal.sqrt C.toNNReal : ℝ≥0) : ℝ) ^ 2 = max C 0 := by
    rw [Real.coe_sqrt, Real.sq_sqrt (NNReal.coe_nonneg _), Real.coe_toNNReal']
  refine ⟨NNReal.sqrt C.toNNReal, ε.toNNReal⁻¹, fun θ hθ => ?_⟩
  have hθ' : θ ∈ Icc (a - ε) (b + ε) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hmem : ∀ t : ℝ, ((ε.toNNReal⁻¹ : ℝ≥0) : ℝ) * |t| < 1 →
      θ + t ∈ Icc (a - ε) (b + ε) := by
    intro t ht
    rw [NNReal.coe_inv, Real.coe_toNNReal _ hε.le, inv_mul_lt_iff₀ hε, mul_one] at ht
    obtain ⟨h1, h2⟩ := abs_lt.mp ht
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · refine ((F.integrable_exp_mul_law_of_mem (hab (hmem t ht))).const_mul
      (exp (-(t * deriv F.logPartition θ)))).congr (ae_of_all _ fun y => ?_)
    change exp (-(t * deriv F.logPartition θ)) * exp (t * y) =
      exp (t * (y - deriv F.logPartition θ))
    rw [← exp_add]
    ring_nf
  · -- Taylor's bound `A(θ + t) - A(θ) - t A'(θ) ≤ ν ^ 2 t ^ 2 / 2`.
    have hb := bregman_ge_of_le_deriv2 (fun x hx => (F.hasDerivAt_logPartition (hab hx)).neg)
      (fun x hx => (F.hasDerivAt_deriv_logPartition (hab hx)).neg) hc (hmem t ht) hθ'
    simp only [add_sub_cancel_left, Pi.neg_apply] at hb
    calc mgf (fun y => y - deriv F.logPartition θ) (F.law θ) t
        = exp (F.logPartition (θ + t) - F.logPartition θ - t * deriv F.logPartition θ) :=
          F.integral_exp_mul_sub_deriv_law (hab (hmem t ht))
      _ ≤ exp (((NNReal.sqrt C.toNNReal : ℝ≥0) : ℝ) ^ 2 * t ^ 2 / 2) := by
          rw [hν, exp_le_exp]
          linarith

end MathlibExt.Probability.RegularExpFamily
