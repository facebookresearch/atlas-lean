/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.ConformalArea
public import MathlibExt.Analysis.UnivalentClassSSharedDefs
import MathlibExt.Analysis.Complex.LogOnBall
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dirichlet energy of the regular part of the logarithm

For a normalized univalent function `f`, write `f z = z * exp (g z)`. On each circle
about zero, the pole `1/z` in the logarithmic derivative is orthogonal to `g'`.
-/

public section

open Set Metric Real MeasureTheory Filter
open scoped Topology
open MathlibExt.Analysis.UnivalentClassSShared

namespace Complex

variable {f g : ℂ → ℂ}

/-- A normalized univalent function has a holomorphic logarithm after removing its simple
zero at the origin. The logarithm can be chosen to vanish at zero. -/
theorem exists_log_regularPart (hf : IsNormalizedUnivalent f) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = z * cexp (g z) := by
  obtain ⟨hd, hi, h0, h1⟩ := hf
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hs := (differentiableOn_dslope (isOpen_ball.mem_nhds hz)).mpr hd
  have hn : ∀ z ∈ ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := by
    intro z h
    by_cases he : z = 0
    · rw [he, dslope_same, h1]; exact one_ne_zero
    rw [dslope_of_ne _ he, slope_def_field, sub_zero]
    exact div_ne_zero (sub_ne_zero.mpr (fun e => he (hi h hz e))) he
  obtain ⟨g, hg, hg0, he⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball
    0 1 _ hs hn 0 (by rw [dslope_same, h1, Complex.exp_zero]) hz
  refine ⟨g, hg, hg0, fun z h => ?_⟩
  by_cases hne : z = 0
  · simp [hne, h0]
  rw [he z h, dslope_of_ne _ hne, slope_def_field, h0, sub_zero, sub_zero, mul_div_cancel₀ _ hne]

/-- If `g` is holomorphic on the open unit disk and `f(z) = z exp(g(z))` there, then
`z f'(z) / f(z) = z g'(z) + 1` for `0 < ‖z‖ < 1`. -/
theorem logDeriv_eq_of_log_regularPart
    (hg : DifferentiableOn ℂ g (ball 0 1)) (he : ∀ z ∈ ball (0 : ℂ) 1, f z = z * cexp (g z))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    z * (deriv f z / f z) = z * deriv g z + 1 := by
  have heq : f =ᶠ[𝓝 z] fun w => w * cexp (g w) := eventually_of_mem (isOpen_ball.mem_nhds hz) he
  have hd := ((hasDerivAt_id' z).fun_mul
    (hg.hasDerivAt (isOpen_ball.mem_nhds hz)).cexp).congr_of_eventuallyEq heq
  rw [hd.deriv, he z hz]
  field_simp [Complex.exp_ne_zero]
  ring

private lemma circleAverage_log_regularPart_le (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (he : ∀ z ∈ ball (0 : ℂ) 1, f z = z * cexp (g z))
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    circleAverage (fun z => ‖deriv g z‖ ^ 2) 0 r ≤
      circleAverage (fun z => ‖deriv f z / f z‖ ^ 2) 0 r := by
  have hsub : sphere (0 : ℂ) r ⊆ ball 0 1 :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
  have hn (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) : z ≠ 0 :=
    norm_pos_iff.mp (by simpa [show ‖z‖ = r by simpa [mem_sphere] using hz] using hr)
  let H (z : ℂ) := z * deriv g z
  have hd : DifferentiableOn ℂ H (ball 0 1) := differentiableOn_id.mul (hg.deriv isOpen_ball)
  have hi := (hd.continuousOn.mono hsub).circleIntegrable hr.le
  have hmean : circleAverage H 0 r = 0 := by
    have hc : DiffContOnCl ℂ H (ball 0 |r|) :=
      (hd.mono (closure_ball_subset_closedBall.trans
        (closedBall_subset_ball ((abs_of_pos hr).trans_lt hr1)))).diffContOnCl
    rw [hc.circleAverage]
    simp [H]
  have hc : circleAverage (fun z => (2 / r ^ 2) • (H z).re) 0 r = 0 := by
    change circleAverage ((2 / r ^ 2) • (reCLM ∘ H)) 0 r = 0
    rw [circleAverage_smul, reCLM.circleAverage_comp_comm hi, hmean, map_zero, smul_zero]
  let P (z : ℂ) := ‖deriv g z‖ ^ 2
  let Q (z : ℂ) := (2 / r ^ 2) • (H z).re
  have hP : ContinuousOn P (sphere 0 r) :=
    ((hg.deriv isOpen_ball).continuousOn.mono hsub).norm.pow 2
  have hQ : ContinuousOn Q (sphere 0 r) :=
    (reCLM.continuous.comp_continuousOn (hd.continuousOn.mono hsub)).const_smul (2 / r ^ 2)
  have hR : ContinuousOn (fun z => ‖deriv f z / f z‖ ^ 2) (sphere (0 : ℂ) r) := by
    refine (((hf.deriv isOpen_ball).continuousOn.mono hsub).div
      (hf.continuousOn.mono hsub) ?_).norm.pow 2
    intro z hz
    rw [he z (hsub hz)]
    exact mul_ne_zero (hn z hz) (Complex.exp_ne_zero _)
  have hadd := circleAverage_fun_add (hP.circleIntegrable hr.le) (hQ.circleIntegrable hr.le)
  change circleAverage Q 0 r = 0 at hc
  rw [hc, add_zero] at hadd
  change circleAverage P 0 r ≤ _
  rw [← hadd]
  refine circleAverage_mono ((hP.add hQ).circleIntegrable hr.le) (hR.circleIntegrable hr.le) ?_
  intro z hz
  rw [abs_of_pos hr] at hz
  have hzr : ‖z‖ = r := by simpa [mem_sphere] using hz
  have h := congrArg normSq (logDeriv_eq_of_log_regularPart hg he (hsub hz) (hn z hz))
  rw [normSq_add, normSq_mul, normSq_mul, normSq_eq_norm_sq z, hzr, normSq_eq_norm_sq (deriv g z),
    normSq_eq_norm_sq (deriv f z / f z), map_one, map_one, mul_one] at h
  change P z + Q z ≤ _
  simp only [P, Q, H, smul_eq_mul]
  field_simp
  linarith

private lemma integral_log_regularPart_le (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (he : ∀ z ∈ ball (0 : ℂ) 1, f z = z * cexp (g z))
    {a R : ℝ} (ha : 0 < a) (har : a ≤ R) (hR : R < 1) :
    ∫ z in {z : ℂ | ‖z‖ ∈ Ioc a R}, ‖deriv g z‖ ^ 2 ≤
      ∫ z in {z : ℂ | ‖z‖ ∈ Ioc a R}, ‖deriv f z / f z‖ ^ 2 := by
  let S := {z : ℂ | ‖z‖ ∈ Icc a R}
  have hsub : S ⊆ ball (0 : ℂ) 1 := fun z hz => mem_ball_zero_iff.mpr (hz.2.trans_lt hR)
  have hp : ContinuousOn (fun z => ‖deriv g z‖ ^ 2) S :=
    ((hg.deriv isOpen_ball).continuousOn.mono hsub).norm.pow 2
  have hq : ContinuousOn (fun z => ‖deriv f z / f z‖ ^ 2) S := by
    refine (((hf.deriv isOpen_ball).continuousOn.mono hsub).div
      (hf.continuousOn.mono hsub) ?_).norm.pow 2
    intro z hz
    rw [he z (hsub hz)]
    exact mul_ne_zero (norm_pos_iff.mp (ha.trans_le hz.1)) (Complex.exp_ne_zero _)
  have hint {P : ℂ → ℝ} (hc : ContinuousOn P S) :
      IntervalIntegrable (fun r => r • circleAverage P 0 r) volume a R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le har]
    have hm : ContinuousOn (circleAverage P 0) (Icc a R) :=
      Real.ContinuousOn.circleAverage (by simpa [S] using hc) (fun _ h => ha.le.trans h.1)
    exact continuousOn_id.smul hm
  rw [integral_annulus_eq_circleAverage ha.le har hp,
    integral_annulus_eq_circleAverage ha.le har hq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on har
    (hint hp) (hint hq) ?_) (by positivity)
  intro r hr
  exact mul_le_mul_of_nonneg_left (circleAverage_log_regularPart_le hf hg he
    (ha.trans_le hr.1) (hr.2.trans_lt hR)) (ha.le.trans hr.1)

/-- Let `f` be a normalized univalent function on the open unit disk and let `g` be holomorphic
there with `f z = z * exp (g z)`. There is a constant `C` such that for every
`1/2 ≤ R < 1` and every `M ≥ 1` bounding `‖f z‖` on the closed disk `‖z‖ ≤ R`, the Dirichlet
energy of `g` on that closed disk is at most `2π log M + C`. -/
theorem exists_log_regularPart_energy_bound (hf : IsNormalizedUnivalent f)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (he : ∀ z ∈ ball (0 : ℂ) 1, f z = z * cexp (g z)) :
    ∃ C : ℝ, ∀ R M : ℝ, 1 / 2 ≤ R → R < 1 → 1 ≤ M →
      (∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) →
      ∫ z in closedBall (0 : ℂ) R, ‖deriv g z‖ ^ 2 ≤ 2 * π * Real.log M + C := by
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hopen := isOpen_image_of_injOn isOpen_ball (hf.1.mono hsub) (hf.2.1.mono hsub)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0
    ⟨0, mem_ball_self (by norm_num), hf.2.2.1⟩
  let a := min (ε / 2) 1
  have ha : 0 < a := lt_min (by positivity) zero_lt_one
  refine ⟨(∫ z in closedBall (0 : ℂ) (1 / 2), ‖deriv g z‖ ^ 2) - 2 * π * Real.log a, ?_⟩
  intro R M hr hr1 hM hbound
  let S := {z : ℂ | ‖z‖ ∈ Ioc (1 / 2) R}
  have hs : MeasurableSet S := measurableSet_Ioc.preimage (continuous_norm (E := ℂ)).measurable
  have hS : S ⊆ ball (0 : ℂ) 1 := fun _ hz => mem_ball_zero_iff.mpr (hz.2.trans_lt hr1)
  have him (z : ℂ) (hz : z ∈ S) : ‖f z‖ ∈ Ioc a M := by
    refine ⟨?_, hbound z (mem_closedBall_zero_iff.mpr hz.2)⟩
    by_contra! h
    have hh : ‖f z‖ < ε := h.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    obtain ⟨w, hw, heq⟩ := hball (mem_ball_zero_iff.mpr hh)
    have hwz := hf.2.1 (hsub hw) (hS hz) heq
    exact (not_lt.mpr hz.1.le) (hwz ▸ mem_ball_zero_iff.mp hw)
  have hlog := integral_norm_logDeriv_sq_le hs
    (fun z hz => hf.1.differentiableAt (isOpen_ball.mem_nhds (hS hz))) (hf.2.1.mono hS)
    ha ((min_le_right _ _).trans hM) him
  rw [Real.log_div (zero_lt_one.trans_le hM).ne' ha.ne'] at hlog
  have h := (integral_log_regularPart_le hf.1 hg he (by norm_num) hr hr1).trans hlog
  have hset : {z : ℂ | ‖z‖ ∈ Ioc (1 / 2) R} =
      closedBall 0 R \ closedBall 0 (1 / 2) := by
    ext z
    simp [and_comm]
  have hi : IntegrableOn (fun z => ‖deriv g z‖ ^ 2) (closedBall (0 : ℂ) R) := by
    have hc := (hg.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hr1 (x := 0))
    exact (hc.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  rw [hset, setIntegral_sdiff measurableSet_closedBall hi (closedBall_subset_closedBall hr)] at h
  linarith

end Complex
