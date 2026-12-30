/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Binary
public import MathlibExt.Analysis.TwoPhaseSquare.Level
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A nonzero curl test on a rectangle

Near `(π/4, π/8)` the high-gradient set is the half-rectangle to the right of `π/4`.
For a product bump, integration by parts cancels the two interior terms, leaving a nonzero
boundary integral on that vertical line.
-/

open MeasureTheory Filter Topology Set Function Metric Real InnerProductSpace
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "V" => Lp E 2 (volume : Measure E)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
local notation "a" => (π / 4)
local notation "b" => (π / 8)
local notation "I" => Ioo a (π / 2)
local notation "J" => Ioo (0 : ℝ) a

private def p : ContDiffBump a := ⟨π / 32, π / 16, by positivity, by linarith [pi_pos]⟩
private def q : ContDiffBump b := ⟨π / 32, π / 16, by positivity, by linarith [pi_pos]⟩
private def test (x : E) := p (x 0) * q (x 1)
private def box : Set E := {x | x 0 ∈ I ∧ x 1 ∈ J}

private lemma inside {x : E} (hx : x ∈ tsupport test) : x 0 ∈ Ioo (0 : ℝ) (π / 2) ∧ x 1 ∈ J := by
  have hπ := pi_pos
  have hs : support test ⊆ {x : E | x 0 ∈ closedBall a p.rOut ∧ x 1 ∈ closedBall b q.rOut} := by
    intro y hy
    have e : p (y 0) * q (y 1) ≠ 0 := hy
    change y 0 ∈ closedBall a p.rOut ∧ y 1 ∈ closedBall b q.rOut
    rw [← p.tsupport_eq, ← q.tsupport_eq]
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul e), subset_tsupport _ (right_ne_zero_of_mul e)⟩
  have hc : IsClosed {x : E | x 0 ∈ closedBall a p.rOut ∧ x 1 ∈ closedBall b q.rOut} :=
    (isClosed_closedBall.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_closedBall.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  obtain ⟨hx₀, hx₁⟩ := closure_minimal hs hc hx
  rw [Real.closedBall_eq_Icc] at hx₀ hx₁
  simp only [p, q, mem_Icc] at hx₀ hx₁
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma test_smooth : IsTestFunctionOn square test := by
  have hs : tsupport test ⊆ square := by
    intro x hx
    obtain ⟨h, k⟩ := inside hx
    exact ⟨⟨h.1, by linarith [h.2, pi_pos]⟩, ⟨k.1, by linarith [k.2, pi_pos]⟩⟩
  have hc := HasCompactSupport.of_support_subset_isCompact square_bounded.isCompact_closure
    ((subset_tsupport test).trans (hs.trans subset_closure))
  exact ⟨(p.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    (q.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff), hc, hs⟩

private lemma in_high {x : E} (hx : x ∈ tsupport test) : x ∈ high ↔ x ∈ box := by
  obtain ⟨h, k⟩ := inside hx
  have hy := cos_pos_of_mem_Ioo (show 2 * x 1 ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [k.1, pi_pos], by linarith [k.2]⟩)
  constructor
  · intro hmem
    have hg : 1 / 2 < ‖gradient sine x‖ ^ 2 := hmem.2
    rw [sine_norm] at hg
    refine ⟨⟨?_, h.2⟩, k⟩
    by_contra! hle
    have hp := cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [h.1, pi_pos] : -(π / 2) ≤ 2 * x 0) (by linarith)
    linarith [mul_nonneg hp hy.le]
  · intro hmem
    refine ⟨test_smooth.2.2 hx, ?_⟩
    change 1 / 2 < ‖gradient sine x‖ ^ 2
    rw [sine_norm]
    have hx' := cos_neg_of_pi_div_two_lt_of_lt (by linarith [hmem.1.1] : π / 2 < 2 * x 0)
      (by linarith [h.2, pi_pos])
    linarith [mul_neg_of_neg_of_pos hx' hy]

private lemma integrand (x : E) :
    fderiv ℝ test x (gradient sine x 1 • e₀ - gradient sine x 0 • e₁) =
      sin (x 0) * deriv p (x 0) * (cos (x 1) * q (x 1)) -
        cos (x 0) * p (x 0) * (sin (x 1) * deriv q (x 1)) := by
  have hd₀ : HasFDerivAt (fun y : E => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hd₁ : HasFDerivAt (fun y : E => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hp := ((p.contDiff (n := ⊤)).differentiable (by simp) (x 0)).hasDerivAt
  have hq := ((q.contDiff (n := ⊤)).differentiable (by simp) (x 1)).hasDerivAt
  have hp' := HasDerivAt.comp_hasFDerivAt (h₂ := ⇑p) (f := fun y : E => y 0) x hp hd₀
  have hq' := HasDerivAt.comp_hasFDerivAt (h₂ := ⇑q) (f := fun y : E => y 1) x hq hd₁
  have he : fderiv ℝ test x = _ := (hp'.mul hq').fderiv
  have h (i : Fin 2) : gradient sine x i = fderiv ℝ sine x (EuclideanSpace.single i 1) := by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  rw [h 0, h 1, (sine_partials x).1, (sine_partials x).2, he]
  simp
  ring

private lemma restrict_curl {G : V} (hG : G =ᵐ[volume] square.indicator (gradient sine)) :
    curlTest test (part high_open.measurableSet G) = ∫ x in box,
      sin (x 0) * deriv p (x 0) * (cos (x 1) * q (x 1)) -
        cos (x 0) * p (x 0) * (sin (x 1) * deriv q (x 1)) := by
  have hm : MeasurableSet box := (measurableSet_Ioo.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)
  simp_rw [← integrand]
  rw [← integral_indicator hm]
  unfold curlTest
  apply integral_congr_ae
  filter_upwards [part_ae high_open.measurableSet G, hG] with x hx hx'
  rw [hx]
  by_cases h : x ∈ tsupport test
  · have hs := test_smooth.2.2 h
    by_cases hbox : x ∈ box
    · rw [indicator_of_mem ((in_high h).mpr hbox), hx', indicator_of_mem hs, indicator_of_mem hbox]
    · rw [indicator_of_notMem (mt (in_high h).mp hbox), indicator_of_notMem hbox]
      simp
  · by_cases hbox : x ∈ box <;> simp [hbox, fderiv_of_notMem_tsupport ℝ h]

private lemma separate :
    (∫ x in box, sin (x 0) * deriv p (x 0) * (cos (x 1) * q (x 1)) -
      cos (x 0) * p (x 0) * (sin (x 1) * deriv q (x 1))) =
    (∫ t in I, sin t * deriv p t) * (∫ t in J, cos t * q t) -
      (∫ t in I, cos t * p t) * (∫ t in J, sin t * deriv q t) := by
  let e : E ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  let f (t : ℝ) := sin t * deriv p t
  let g (t : ℝ) := cos t * q t
  let k (t : ℝ) := cos t * p t
  let m (t : ℝ) := sin t * deriv q t
  let F (z : ℝ × ℝ) := f z.1 * g z.2 - k z.1 * m z.2
  have hp := (p.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hq := (q.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hf : IntegrableOn f I := ((continuous_sin.mul hp).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self
  have hg : IntegrableOn g J := ((continuous_cos.mul q.continuous).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self
  have hk : IntegrableOn k I := ((continuous_cos.mul p.continuous).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self
  have hm : IntegrableOn m J := ((continuous_sin.mul hq).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self
  have eq := (he.restrict_preimage (measurableSet_Ioo.prod measurableSet_Ioo :
    MeasurableSet (I ×ˢ J))).integral_comp e.measurableEmbedding F
  refine eq.trans ?_
  rw [← Measure.prod_restrict]
  unfold F
  rw [integral_sub (hf.mul_prod hg) (hk.mul_prod hm), integral_prod_mul, integral_prod_mul]

private lemma edges : (∫ t in I, sin t * deriv p t) = -sin a - (∫ t in I, cos t * p t) ∧
    (∫ t in J, sin t * deriv q t) = -(∫ t in J, cos t * q t) := by
  have ibp (x y : ℝ) (h : x ≤ y) (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) :
      (∫ t in Ioo x y, sin t * deriv r t) = sin y * r y - sin x * r x -
        ∫ t in Ioo x y, cos t * r t := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h]
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => hasDerivAt_sin t)
      (fun t _ => (hr.differentiable (by simp) t).hasDerivAt)
      (continuous_cos.intervalIntegrable _ _)
      ((hr.continuous_deriv (by simp)).intervalIntegrable _ _)
  have hp : p (π / 2) = 0 := p.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_pos (by linarith [pi_pos] : 0 < π / 2 - a)]
    change π / 16 ≤ _
    linarith [pi_pos])
  have hq : q a = 0 := q.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_pos (by linarith [pi_pos] : 0 < a - b)]
    change π / 16 ≤ _
    linarith [pi_pos])
  have he : p a = 1 := p.one_of_mem_closedBall (mem_closedBall_self p.rIn_pos.le)
  rw [ibp a (π / 2) (by linarith [pi_pos]) p p.contDiff,
    ibp 0 a (by positivity) q q.contDiff, hp, hq, he, sin_zero]
  simp

private lemma trace_pos : 0 < ∫ t in J, cos t * q t := by
  have hs (t : ℝ) (ht : t ∉ J) : q t = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    rw [q.tsupport_eq, Real.closedBall_eq_Icc]
    rintro ⟨hl, hu⟩
    change b - π / 16 ≤ t at hl
    change t ≤ b + π / 16 at hu
    exact ht ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hcos (t : ℝ) (ht : t ∈ J) : 0 < cos t :=
    cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, pi_pos]⟩
  have hc : Continuous (fun t => cos t * q t) := continuous_cos.mul q.continuous
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hs t ht, mul_zero]]
  apply integral_pos_of_integrable_nonneg_ne_zero (x := b) hc
    (hc.integrable_of_hasCompactSupport q.hasCompactSupport.mul_left)
  · intro t
    by_cases ht : t ∈ J
    · exact mul_nonneg (hcos t ht).le q.nonneg
    · simp [hs t ht]
  · rw [q.one_of_mem_closedBall (mem_closedBall_self q.rIn_pos.le), mul_one]
    exact (hcos b ⟨by positivity, by linarith [pi_pos]⟩).ne'

/-- The zero-extended sine gradient, restricted to the high region, has a strictly negative
curl pairing with a smooth test supported compactly in the square. -/
public theorem rectangle_curl {G : V} (hG : G =ᵐ[volume] square.indicator (gradient sine)) :
    ∃ φ, IsTestFunctionOn square φ ∧ curlTest φ (part high_open.measurableSet G) < 0 := by
  refine ⟨test, test_smooth, ?_⟩
  rw [restrict_curl hG, separate, edges.1, edges.2]
  have h := sin_pos_of_pos_of_lt_pi (by positivity : 0 < a) (by linarith [pi_pos])
  linarith only [mul_pos h trace_pos]

end MathlibExt.Analysis.TwoPhaseSquare
