/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLS
public import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.QuadraticRecursion
import MathlibExt.Probability.GaussianLipschitzConcentration
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.ProfileInequality
import MathlibExt.Probability.Geometry.ThinShellWidth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Isoperimetry of isotropic log-concave measures from the variance of quadratic forms

The functional isoperimetric inequality for measures with bounded support passes to isotropic
log-concave measures by restriction to balls, and then to sets by smooth approximations of their
indicator functions.
-/

open MeasureTheory Real Set Filter Topology Finset Matrix
open scoped ENNReal RealInnerProductSpace ContDiff NNReal
open MathlibExt.Probability.ThinShell

public noncomputable section
namespace MathlibExt.Probability.ThinShell.Localization

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {R : ℝ} {p f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The constant of the functional isoperimetric inequality in dimension `n`, in terms of the
constant `K` for quadratic forms. -/
private def isoC (n : ℕ) (K : ℝ) : ℝ := 96 * √(262144 * K * (2 + log (12 * n)))

/-- **A functional isoperimetric inequality for log-concave measures with bounded support** and
covariance at most `2`. -/
private theorem mul_one_sub_integral_le [IsProbabilityMeasure μ] (hn : 0 < n)
    (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : KB n K)
    (hcov : ∀ θ, (∫ x, (⟪θ, x⟫ - ∫ y, ⟪θ, y⟫ ∂μ) ^ 2 ∂μ) ≤ 2 * ‖θ‖ ^ 2)
    (hf : ContDiff ℝ 2 f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    (∫ x, f x ∂μ) * (1 - ∫ x, f x ∂μ) ≤ isoC n K * (∫ x, ‖fderiv ℝ f x‖ ∂μ) +
      6 * ∫ x, prof (f x * (1 - f x)) ∂μ := by
  have hfc := hf.continuous
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g μ := int_cont ha hg
  set I := ∫ x, ‖fderiv ℝ f x‖ ∂μ
  set P := ∫ x, prof (f x * (1 - f x)) ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hP : 0 ≤ P := integral_nonneg fun x =>
    prof_nonneg (mul_nonneg (h0 x) (sub_nonneg.mpr (h1 x)))
  have hC : 0 ≤ isoC n K := by unfold isoC; positivity
  have hrhs : 0 ≤ isoC n K * I + 6 * P := by positivity
  have hp0 : 0 ≤ ∫ x, f x ∂μ := integral_nonneg h0
  have hp1 : (∫ x, f x ∂μ) ≤ 1 := by
    have h2 := integral_mono (hi hfc) (integrable_const (1 : ℝ)) h1
    simpa using h2
  set p₀ := ∫ x, f x ∂μ
  rcases hp0.eq_or_lt with h2 | h2
  · rw [← h2, zero_mul]
    exact hrhs
  rcases hp1.eq_or_lt with h3 | h3
  · rw [h3, sub_self, mul_zero]
    exact hrhs
  set v₀ := p₀ * (1 - p₀) with hv₀
  have hv₀m : v₀ ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos h2 (by linarith), by nlinarith⟩
  have hL1 := one_lt_ell hv₀m
  set L := ell v₀
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 2 ≤ log (12 * n) := by
    rw [le_log_iff_exp_le (by positivity)]
    have h4 : exp 2 ≤ 12 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [exp_one_lt_d9, exp_pos 1]
    linarith
  set q := ⌈L + log (12 * n)⌉₊ with hq_def
  have hqL : L + log (12 * n) ≤ q := Nat.le_ceil _
  have hq3 : 3 ≤ q := by
    have h4 : (2 : ℝ) < q := by linarith
    have h5 : 2 < q := by exact_mod_cast h4
    omega
  have hqU : (q : ℝ) ≤ L * (2 + log (12 * n)) := by
    have h4 := Nat.ceil_lt_add_one (show 0 ≤ L + log (12 * n) by linarith)
    have h5 : log (12 * n) ≤ L * log (12 * n) := le_mul_of_one_le_left (by linarith) hL1.le
    linarith
  have hK0 : 0 < K := by linarith
  have hB := prof_integral_le hn ha hp hd hK1 hK two_pos hcov hf h0 h1 h2 h3 hq3 hqL
  have hs1 := one_le_sqrt_ell hv₀m
  have hsq : √(131072 * 2 * q * K) ≤ √L * √(262144 * K * (2 + log (12 * n))) := by
    rw [← sqrt_mul (by linarith)]
    apply sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_left hqU (show 0 ≤ 262144 * K by positivity)
    linarith
  have hB2 : √L * v₀ ≤ √L * (isoC n K * I + 6 * P) := by
    have h4 : √L * v₀ = prof v₀ := mul_comm _ _
    rw [h4]
    refine hB.trans ?_
    have h5 := mul_le_mul_of_nonneg_right hsq hI
    have h6 : P ≤ √L * P := le_mul_of_one_le_left hP hs1
    unfold isoC
    linarith
  exact le_of_mul_le_mul_left hB2 (by linarith)

/-! ### Restriction to balls -/

/-- For an isotropic measure, the second moment of a linear functional is the square of its
norm. -/
private lemma integral_inner_sq (hμ : IsIsotropicLogConcave μ) (θ : E) :
    Integrable (fun x => ⟪θ, x⟫ ^ 2) μ ∧ (∫ x, ⟪θ, x⟫ ^ 2 ∂μ) = ‖θ‖ ^ 2 := by
  obtain ⟨_, _, _, hm⟩ := hμ
  have e (x : E) : ⟪θ, x⟫ ^ 2 = ∑ i, ∑ j, θ i * θ j * (x i * x j) := by
    rw [PiLp.inner_apply, sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hij (i j : Fin n) : Integrable (fun x : E => θ i * θ j * (x i * x j)) μ :=
    (hm i j).1.const_mul _
  simp_rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j,
    EuclideanSpace.real_norm_sq_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hij i j]
  simp_rw [integral_const_mul, (hm i _).2]
  simp [sq]

/-- **A functional isoperimetric inequality for isotropic log-concave measures.** -/
private theorem isotropic_mul_one_sub_integral_le (hn : 0 < n) (hμ : IsIsotropicLogConcave μ)
    {K : ℝ} (hK1 : 1 ≤ K) (hK : KB n K) (hf : ContDiff ℝ 2 f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) (hf' : Integrable (fun x => ‖fderiv ℝ f x‖) μ) :
    (∫ x, f x ∂μ) * (1 - ∫ x, f x ∂μ) ≤ isoC n K * (∫ x, ‖fderiv ℝ f x‖ ∂μ) +
      6 * ∫ x, prof (f x * (1 - f x)) ∂μ := by
  obtain ⟨hprob, ⟨p, hp, hd⟩, _, _⟩ := id hμ
  let ν (k : ℕ) := μ.restrict (Metric.closedBall (0 : E) (k : ℝ))
  let a (k : ℕ) := ∫ _ : E, (1 : ℝ) ∂ν k
  have hball {g : E → ℝ} (hg : Integrable g μ) :
      Tendsto (fun k => ∫ x, g x ∂ν k) atTop (𝓝 (∫ x, g x ∂μ)) :=
    (aecover_closedBall tendsto_natCast_atTop_atTop).integral_tendsto_of_countably_generated hg
  have ha : Tendsto a atTop (𝓝 1) := by
    have h := hball (integrable_const (1 : ℝ))
    rwa [show (∫ _ : E, (1 : ℝ) ∂μ) = 1 by simp] at h
  have he : shellTilt (0 : E) 0 = 0 := by ext; simp [shellTilt]
  have hev (k : ℕ) (g : E → ℝ) :
      (∫ x, g x ∂(ν k).tilted (shellTilt 0 0)) = (∫ x, g x ∂ν k) / a k := by
    simp only [he, integral_tilted, Pi.zero_apply, exp_zero, smul_eq_mul, div_mul_eq_mul_div,
      one_mul, integral_div]
    rfl
  have hlim {g : E → ℝ} (hg : Integrable g μ) :
      Tendsto (fun k => ∫ x, g x ∂(ν k).tilted (shellTilt 0 0)) atTop (𝓝 (∫ x, g x ∂μ)) := by
    have h := (hball hg).div ha one_ne_zero
    rw [div_one] at h
    refine h.congr fun k => ?_
    rw [hev]
    rfl
  have hfc := hf.continuous
  have hfi : Integrable f μ := (integrable_const (1 : ℝ)).mono' hfc.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
  have hpc : Continuous fun x => prof (f x * (1 - f x)) := continuous_prof.comp (by fun_prop)
  have hpi : Integrable (fun x => prof (f x * (1 - f x))) μ := by
    refine (integrable_const (1 : ℝ)).mono' hpc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h2 : 0 ≤ f x * (1 - f x) := mul_nonneg (h0 x) (sub_nonneg.mpr (h1 x))
    rw [Real.norm_of_nonneg (prof_nonneg h2)]
    rcases h2.eq_or_lt with h3 | h3
    · rw [← h3]
      simp [prof]
    · exact prof_le_one ⟨h3, by nlinarith [h0 x, h1 x]⟩
  refine le_of_tendsto_of_tendsto ((hlim hfi).mul ((hlim hfi).const_sub 1))
    (((hlim hf').const_mul (isoC n K)).add ((hlim hpi).const_mul 6)) ?_
  filter_upwards [ha.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with k hk
  have hk0 : 0 < a k := lt_trans (by norm_num) hk
  have hne : NeZero (ν k) := ⟨fun h => by simp [a, h] at hk0⟩
  let s := Metric.closedBall (0 : E) (k : ℝ)
  have hsm : MeasurableSet s := measurableSet_closedBall
  have hae : ∀ᵐ x ∂ν k, x ∈ Metric.closedBall (0 : E) k := ae_restrict_mem hsm
  have heq : ν k = volume.withDensity (fun x => ENNReal.ofReal (s.indicator p x)) := by
    change μ.restrict s = _
    rw [hd, restrict_withDensity hsm, ← withDensity_indicator hsm]
    exact congrArg (Measure.withDensity (volume : Measure E))
      (indicator_comp_of_zero (s := s) (f := p) ENNReal.ofReal_zero)
  obtain ⟨p', hp', hd'⟩ := exists_density_tilted
    (restricted_density hp hsm (convex_closedBall _ _)) heq 0 le_rfl
  have hpr := tilted_prob hae 0 0
  refine mul_one_sub_integral_le hn (tilted_ae hae 0 0) hp' hd' hK1 hK (fun θ => ?_) hf h0 h1
  -- the covariance of the restriction
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g ((ν k).tilted (shellTilt 0 0)) :=
    tilted_int hae hg 0 0
  set m := ∫ y, ⟪θ, y⟫ ∂(ν k).tilted (shellTilt 0 0) with hm
  have h2 : (∫ x, (⟪θ, x⟫ - m) ^ 2 ∂(ν k).tilted (shellTilt 0 0)) ≤
      ∫ x, ⟪θ, x⟫ ^ 2 ∂(ν k).tilted (shellTilt 0 0) := by
    have e : (fun x : E => (⟪θ, x⟫ - m) ^ 2) = fun x => ⟪θ, x⟫ ^ 2 - 2 * m * ⟪θ, x⟫ + m ^ 2 := by
      funext x; ring
    rw [e, integral_add (hi (by fun_prop)) (integrable_const _), integral_sub (hi (by fun_prop))
      (hi (by fun_prop)), integral_const_mul, integral_const, probReal_univ, one_smul, ← hm]
    linarith [sq_nonneg m]
  refine h2.trans ?_
  rw [hev, div_le_iff₀ hk0]
  obtain ⟨h3, h4⟩ := integral_inner_sq hμ θ
  have h5 : (∫ x, ⟪θ, x⟫ ^ 2 ∂ν k) ≤ ‖θ‖ ^ 2 := by
    rw [← h4]
    exact setIntegral_le_integral h3 (ae_of_all _ fun _ => sq_nonneg _)
  have h6 : ‖θ‖ ^ 2 * 1 ≤ ‖θ‖ ^ 2 * (2 * a k) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  linarith

/-! ### Smooth approximations of indicator functions -/

/-- A bound for the derivative of the smooth transition function. -/
private lemma exists_smoothTransition_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s, |deriv Real.smoothTransition s| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (hC s hs).trans (le_max_left _ _)
  have h0 : deriv Real.smoothTransition s = 0 := by
    rcases not_and_or.mp hs with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.mp h)] with r hr
        exact Real.smoothTransition.zero_of_nonpos hr.le
      rw [he.deriv_eq, deriv_const]
    · have he : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.mp h)] with r hr
        exact Real.smoothTransition.one_of_one_le hr.le
      rw [he.deriv_eq, deriv_const]
  rw [h0, abs_zero]
  exact zero_le_one.trans (le_max_right _ _)

/-- A smooth function that is `1` on a set and `0` outside a closed thickening of it, with a bound
for its derivative. -/
private lemma exists_cutoff {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ s, |deriv Real.smoothTransition s| ≤ C)
    {S : Set E} (hS : S.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : E → ℝ, ContDiff ℝ 2 f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ (∀ x ∈ S, f x = 1) ∧
      (∀ x ∉ Metric.cthickening ε S, f x = 0) ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ 2 * C / ε := by
  obtain ⟨G, hG, hGL, hGd⟩ :=
    HighDimensionalStatisticsWanted.exists_contDiff_lipschitzWith_abs_sub_le
      (Metric.lipschitz_infDist_pt S) (show 0 < ε / 4 by positivity)
  let u (x : E) := 2 * (3 / 4 - G x / ε)
  have hu : ContDiff ℝ 2 u :=
    contDiff_const.mul (contDiff_const.sub ((hG.of_le (by simp)).div_const ε))
  refine ⟨fun x => Real.smoothTransition (u x), Real.smoothTransition.contDiff.comp hu,
    fun x => Real.smoothTransition.nonneg _, fun x => Real.smoothTransition.le_one _,
    fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · apply Real.smoothTransition.one_of_one_le
    have h1 := (abs_le.mp (hGd x)).2
    rw [Metric.infDist_zero_of_mem hx, sub_zero] at h1
    have h2 : G x / ε ≤ 1 / 4 := by
      rw [div_le_iff₀ hε]
      linarith
    unfold u
    linarith
  · apply Real.smoothTransition.zero_of_nonpos
    have h1 := (abs_le.mp (hGd x)).1
    have h2 : ε < Metric.infDist x S := by
      by_contra! h
      refine hx (Metric.mem_cthickening_iff.mpr ?_)
      rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hS)]
      exact ENNReal.ofReal_le_ofReal h
    have h3 : 3 / 4 ≤ G x / ε := by
      rw [le_div_iff₀ hε]
      linarith
    unfold u
    linarith
  · have hGd1 : DifferentiableAt ℝ G x := hG.differentiable (by simp) x
    have hud : HasFDerivAt u ((-(2 / ε)) • fderiv ℝ G x) x := by
      have h1 := ((hGd1.hasFDerivAt.mul_const (ε⁻¹)).const_sub (3 / 4)).const_mul 2
      refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      · ext y
        simp
        ring
      · simp only [u]
        ring
    have hsd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u x)) (u x) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    change ‖fderiv ℝ (Real.smoothTransition ∘ u) x‖ ≤ _
    rw [(hsd.comp_hasFDerivAt x hud).fderiv, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, abs_of_pos (show 0 < 2 / ε by positivity)]
    have h1 : ‖fderiv ℝ G x‖ ≤ 1 := by simpa using norm_fderiv_le_of_lipschitz ℝ hGL
    have h2 : 2 / ε * ‖fderiv ℝ G x‖ ≤ 2 / ε * 1 := by gcongr
    calc |deriv Real.smoothTransition (u x)| * (2 / ε * ‖fderiv ℝ G x‖) ≤ C * (2 / ε * 1) :=
          mul_le_mul (hC _) h2 (by positivity) (by linarith)
      _ = 2 * C / ε := by ring

/-- The isoperimetric inequality for a set and its closed thickening. -/
private lemma measure_mul_compl_le (hn : 0 < n) (hμ : IsIsotropicLogConcave μ) {K : ℝ}
    (hK1 : 1 ≤ K) (hK : KB n K) {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ s, |deriv Real.smoothTransition s| ≤ C) {S : Set E} (hS : MeasurableSet S)
    (hSn : S.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    μ.real S * (1 - μ.real S) ≤ (2 * C * isoC n K / ε + 7) *
      (μ.real (Metric.cthickening ε S) - μ.real S) := by
  have : IsProbabilityMeasure μ := hμ.1
  obtain ⟨f, hf, h0, h1, hfS, hfT, hf'⟩ := exists_cutoff hC1 hC hSn hε
  set T := Metric.cthickening ε S with hT
  have hTm : MeasurableSet T := Metric.isClosed_cthickening.measurableSet
  have hST : S ⊆ T := Metric.self_subset_cthickening S
  have hD : μ.real (T \ S) = μ.real T - μ.real S := measureReal_sdiff hST hS
  have hfc := hf.continuous
  have hf'c : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hC0 : 0 ≤ isoC n K := by unfold isoC; positivity
  -- the function is constant outside the shell
  have hshell (x : E) (hx : x ∉ T \ S) : f x = 0 ∨ f x = 1 := by
    by_cases hxT : x ∈ T
    · exact Or.inr (hfS x (by_contra fun h => hx ⟨hxT, h⟩))
    · exact Or.inl (hfT x hxT)
  have hgrad (x : E) : ‖fderiv ℝ f x‖ ≤ (T \ S).indicator (fun _ => 2 * C / ε) x := by
    by_cases hx : x ∈ T \ S
    · rw [indicator_of_mem hx]
      exact hf' x
    · rw [indicator_of_notMem hx]
      have h2 : fderiv ℝ f x = 0 := by
        rcases hshell x hx with h | h
        · exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => by rw [h]; exact h0 y)
        · exact IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y => by rw [h]; exact h1 y)
      rw [h2, norm_zero]
  have hprof (x : E) : prof (f x * (1 - f x)) ≤ (T \ S).indicator (fun _ => 1) x := by
    by_cases hx : x ∈ T \ S
    · rw [indicator_of_mem hx]
      have h2 : 0 ≤ f x * (1 - f x) := mul_nonneg (h0 x) (sub_nonneg.mpr (h1 x))
      rcases h2.eq_or_lt with h3 | h3
      · rw [← h3]
        simp [prof]
      · exact prof_le_one ⟨h3, by nlinarith [h0 x, h1 x]⟩
    · rw [indicator_of_notMem hx]
      rcases hshell x hx with h | h <;> simp [h, prof]
  have hDm : MeasurableSet (T \ S) := hTm.diff hS
  have hind (c : ℝ) : Integrable ((T \ S).indicator fun _ : E => c) μ :=
    (integrable_const c).indicator hDm
  have hgi : Integrable (fun x => ‖fderiv ℝ f x‖) μ :=
    (hind (2 * C / ε)).mono' hf'c.norm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [norm_norm]; exact hgrad x)
  have hpc : Continuous fun x => prof (f x * (1 - f x)) := continuous_prof.comp (by fun_prop)
  have hpi : Integrable (fun x => prof (f x * (1 - f x))) μ :=
    (hind 1).mono' hpc.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (prof_nonneg (mul_nonneg (h0 x) (sub_nonneg.mpr (h1 x))))]
      exact hprof x)
  have hI : (∫ x, ‖fderiv ℝ f x‖ ∂μ) ≤ 2 * C / ε * μ.real (T \ S) := by
    refine (integral_mono hgi (hind _) hgrad).trans (le_of_eq ?_)
    rw [integral_indicator_const _ hDm, smul_eq_mul, mul_comm]
  have hP : (∫ x, prof (f x * (1 - f x)) ∂μ) ≤ μ.real (T \ S) := by
    refine (integral_mono hpi (hind _) hprof).trans (le_of_eq ?_)
    rw [integral_indicator_const _ hDm, smul_eq_mul, mul_one]
  have hfi : Integrable f μ := (integrable_const (1 : ℝ)).mono' hfc.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
  -- the mean of the function is close to the measure of the set
  have hM1 : μ.real S ≤ ∫ x, f x ∂μ := by
    have h2 : (∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real S := by
      rw [integral_indicator_const _ hS, smul_eq_mul, mul_one]
    rw [← h2]
    refine integral_mono ((integrable_const 1).indicator hS) hfi fun x => ?_
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx, hfS x hx, le_refl]
    · simp only [indicator_of_notMem hx, h0 x]
  have hM2 : (∫ x, f x ∂μ) ≤ μ.real T := by
    have h2 : (∫ x, T.indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real T := by
      rw [integral_indicator_const _ hTm, smul_eq_mul, mul_one]
    rw [← h2]
    refine integral_mono hfi ((integrable_const 1).indicator hTm) fun x => ?_
    by_cases hx : x ∈ T
    · simp only [indicator_of_mem hx, h1 x]
    · simp only [indicator_of_notMem hx, hfT x hx, le_refl]
  have hB := isotropic_mul_one_sub_integral_le hn hμ hK1 hK hf h0 h1 hgi
  rw [hD] at hI hP
  set M := ∫ x, f x ∂μ
  set m := μ.real S
  set d := μ.real T - m with hd
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hm1 : m ≤ 1 := measureReal_le_one
  have hd0 : 0 ≤ d := by linarith
  have h2 : m * (1 - m) - d ≤ M * (1 - M) := by
    have h3 : M * (1 - M) - m * (1 - m) = (M - m) * (1 - M - m) := by ring
    have h4 : -d ≤ (M - m) * (1 - M - m) := by
      have h5 : M ≤ 1 := hM2.trans measureReal_le_one
      nlinarith
    linarith
  have h3 := mul_le_mul_of_nonneg_left hI hC0
  have e : (2 * C * isoC n K / ε + 7) * d = isoC n K * (2 * C / ε * d) + 6 * d + d := by ring
  rw [e]
  linarith

end MathlibExt.Probability.ThinShell.Localization

namespace MathlibExt.Probability.KLS

open MathlibExt.Probability.ThinShell.Localization

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}

/-- The outer Minkowski boundary measure is bounded below in terms of the measure of the set. -/
private lemma measure_mul_compl_le_boundary (hn : 0 < n) (hμ : IsIsotropicLogConcave μ) {K : ℝ}
    (hK1 : 1 ≤ K) (hK : KB n K) {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ s, |deriv Real.smoothTransition s| ≤ C) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hSn : S.Nonempty) :
    ENNReal.ofReal (μ.real S * (1 - μ.real S)) ≤
      ENNReal.ofReal (2 * C * isoC n K) * outerMinkowskiBoundary μ S := by
  have : IsProbabilityMeasure μ := hμ.1
  have hC0 : 0 < isoC n K := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 0 ≤ log (12 * n) := log_nonneg (by linarith)
    unfold isoC
    have : 0 < K := by linarith
    positivity
  set A := 2 * C * isoC n K with hA
  have hA0 : 0 < A := by positivity
  by_cases htop : outerMinkowskiBoundary μ S = ⊤
  · rw [htop, ENNReal.mul_top (by simpa using hA0)]
    exact le_top
  set β := (outerMinkowskiBoundary μ S).toReal with hβ
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
  have hβe : outerMinkowskiBoundary μ S = ENNReal.ofReal β := (ENNReal.ofReal_toReal htop).symm
  rw [hβe, ← ENNReal.ofReal_mul hA0.le]
  apply ENNReal.ofReal_le_ofReal
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- choose a slightly larger bound and a small thickening that satisfies it
  set b := β + η / (2 * A) with hb
  have hbβ : β < b := lt_add_of_pos_right _ (by positivity)
  have hb0 : 0 < b := by linarith
  have hlt : liminf (fun ε : ℝ => (μ (Metric.cthickening ε S) - μ S) / ENNReal.ofReal ε)
      (𝓝[>] 0) < ENNReal.ofReal b := by
    change outerMinkowskiBoundary μ S < _
    rw [hβe]
    exact (ENNReal.ofReal_lt_ofReal_iff hb0).mpr hbβ
  have hfr := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  obtain ⟨ε, hε, hε1⟩ := (hfr.and_eventually
    (Ioo_mem_nhdsGT (show (0 : ℝ) < η / (14 * b) by positivity))).exists
  have hε0 := hε1.1
  have hd : μ.real (Metric.cthickening ε S) - μ.real S ≤ b * ε := by
    have h1 := (ENNReal.div_lt_iff (Or.inl (by simpa using hε0))
      (Or.inl ENNReal.ofReal_ne_top)).mp hε
    rw [← ENNReal.ofReal_mul hb0.le] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1.le
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sub_of_le
      (measure_mono (Metric.self_subset_cthickening S)) (measure_ne_top _ _)] at h2
    exact h2
  have h3 := measure_mul_compl_le hn hμ hK1 hK hC1 hC hS hSn hε0
  rw [← hA] at h3
  refine h3.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_)
  have h4 : (A / ε + 7) * (b * ε) = A * b + 7 * b * ε := by
    field_simp
  rw [h4]
  have h5 : A * b = A * β + η / 2 := by
    rw [hb]
    field_simp
  have h6 : 7 * b * ε ≤ η / 2 := by
    have h7 := hε1.2.le
    rw [le_div_iff₀ (by positivity)] at h7
    linarith
  linarith

/-- **Isoperimetry from the variance of quadratic forms.** There is a universal constant `C > 0`
such that, if `KB n K` holds for some `n ≥ 1` and `K ≥ 1`, then the inverse Cheeger constant of
every isotropic log-concave probability measure in dimension `n` is at most
`C √(K (2 + log (12 n)))`. -/
theorem exists_inverseCheegerConstant_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ {K : ℝ}, 1 ≤ K → KB n K →
      ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ →
        inverseCheegerConstant μ ≤ ENNReal.ofReal (C * √(K * (2 + log (12 * n)))) := by
  obtain ⟨C, hC1, hC⟩ := exists_smoothTransition_bound
  refine ⟨4 * C * (96 * 512), by positivity, fun {n} hn {K} hK1 hK μ hμ => ?_⟩
  have : IsProbabilityMeasure μ := hμ.1
  have hiso : isoC n K = 96 * 512 * √(K * (2 + log (12 * n))) := by
    unfold isoC
    rw [mul_assoc 262144, sqrt_mul (by norm_num), show √(262144 : ℝ) = 512 by
      rw [show (262144 : ℝ) = 512 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    ring
  have hC0 : 0 < isoC n K := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 0 ≤ log (12 * n) := log_nonneg (by linarith)
    rw [hiso]
    have : 0 < K := by linarith
    positivity
  rw [show 4 * C * (96 * 512) * √(K * (2 + log (12 * n))) = 2 * (2 * C * isoC n K) by
    rw [hiso]; ring]
  set A := 2 * C * isoC n K with hA
  have hA0 : 0 < A := by positivity
  rw [inverseCheegerConstant, ENNReal.inv_le_iff_inv_le]
  refine le_sInf ?_
  rintro v ⟨S, hS, h0, h1, rfl⟩
  have hSn : S.Nonempty := nonempty_of_measure_ne_zero h0.ne'
  have hb := measure_mul_compl_le_boundary hn hμ hK1 hK hC1 hC hS hSn
  rw [← hA] at hb
  have hmS : μ S = ENNReal.ofReal (μ.real S) := (ofReal_measureReal (measure_ne_top _ _)).symm
  have hm0 : 0 ≤ μ.real S := measureReal_nonneg
  have hm1 : μ.real S ≤ 1 := measureReal_le_one
  have hmin : min (μ S) (1 - μ S) ≤ ENNReal.ofReal (2 * A) * outerMinkowskiBoundary μ S := by
    have h2 : min (μ S) (1 - μ S) ≤ ENNReal.ofReal (2 * (μ.real S * (1 - μ.real S))) := by
      rw [hmS, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hm0, ← ENNReal.ofReal_min]
      apply ENNReal.ofReal_le_ofReal
      rcases le_total (μ.real S) (1 / 2) with h | h
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    refine h2.trans ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, mul_assoc]
    gcongr
  have hpos : min (μ S) (1 - μ S) ≠ 0 := by
    rw [ne_eq, ← nonpos_iff_eq_zero, min_le_iff, not_or, not_le, not_le]
    exact ⟨h0, tsub_pos_of_lt h1⟩
  have hfin : min (μ S) (1 - μ S) ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top μ S) (min_le_left _ _)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin), mul_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul' hmin

end MathlibExt.Probability.KLS
