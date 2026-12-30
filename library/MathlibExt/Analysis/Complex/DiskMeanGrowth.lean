/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Growth of circular square means

Differentiate the angular mean of a holomorphic function times the conjugate of another.
A full turn contributes no angular derivative, so the two terms in its radial derivative
agree after integration.
-/

public section

open Set Filter Metric MeasureTheory Real
open scoped ComplexConjugate Topology

namespace Complex

variable {F G : ℂ → ℂ} {r : ℝ}

private lemma pair_deriv {γ : ℝ → ℂ} {t : ℝ} {v : ℂ} (hγ : HasDerivAt γ v t)
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hG : DifferentiableOn ℂ G (ball 0 1))
    (hz : γ t ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun s => F (γ s) * conj (G (γ s)))
      (deriv F (γ t) * v * conj (G (γ t)) + F (γ t) * conj (deriv G (γ t) * v)) t := by
  have hf := (hF.hasDerivAt (isOpen_ball.mem_nhds hz)).comp t hγ
  have hg := (hG.hasDerivAt (isOpen_ball.mem_nhds hz)).comp t hγ
  exact hf.fun_mul (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hg)

private lemma radial_pair_deriv (hF : DifferentiableOn ℂ F (ball 0 1))
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hr : |r| < 1) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..2 * π,
      F (circleMap 0 s t) * conj (G (circleMap 0 s t)))
      (∫ t in (0 : ℝ)..2 * π, deriv F (circleMap 0 r t) * cexp (t * I) *
        conj (G (circleMap 0 r t)) + F (circleMap 0 r t) *
          conj (deriv G (circleMap 0 r t) * cexp (t * I))) r := by
  obtain ⟨b, hrb, hb⟩ := exists_between hr
  have hm {s : ℝ} (hs : s ∈ Ioo (-b) b) (t : ℝ) : circleMap 0 s t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero]
    exact (abs_lt.mpr hs).trans hb
  have hs : Ioo (-b) b ∈ 𝓝 r := Ioo_mem_nhds (abs_lt.mp hrb).1 (abs_lt.mp hrb).2
  have hr' := mem_of_mem_nhds hs
  have h1 := hF.deriv isOpen_ball
  have h2 := hG.deriv isOpen_ball
  have hc {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) {s : ℝ} (hs' : s ∈ Ioo (-b) b) :
      Continuous (fun t => H (circleMap 0 s t)) :=
    hH.continuousOn.comp_continuous (continuous_circleMap _ _) (hm hs')
  have hB {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) :
      ∃ M : ℝ, ∀ s ∈ Ioo (-b) b, ∀ t, ‖H (circleMap 0 s t)‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) b).exists_bound_of_continuousOn
      (hH.continuousOn.mono (closedBall_subset_ball hb))
    refine ⟨M, fun s hs' t => hM _ ?_⟩
    rw [mem_closedBall_zero_iff, norm_circleMap_zero]
    exact (abs_lt.mpr hs').le
  obtain ⟨A, hA⟩ := hB hF
  obtain ⟨B, hB'⟩ := hB hG
  obtain ⟨C, hC⟩ := hB h1
  obtain ⟨D, hD⟩ := hB h2
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => F (circleMap 0 s t) * conj (G (circleMap 0 s t)))
    (F' := fun s t => deriv F (circleMap 0 s t) * cexp (t * I) * conj (G (circleMap 0 s t)) +
      F (circleMap 0 s t) * conj (deriv G (circleMap 0 s t) * cexp (t * I)))
    (bound := fun _ => C * B + A * D) (a := 0) (b := 2 * π) (μ := volume) hs ?_ ?_ ?_ ?_
      intervalIntegrable_const ?_).2
  · exact eventually_of_mem hs fun s hs' =>
      ((hc hF hs').mul (continuous_conj.comp (hc hG hs'))).aestronglyMeasurable
  · exact ((hc hF hr').mul (continuous_conj.comp (hc hG hr'))).intervalIntegrable _ _
  · have he : Continuous (fun t : ℝ => cexp (t * I)) := by fun_prop
    exact ((((hc h1 hr').mul he).mul (continuous_conj.comp (hc hG hr'))).add
      ((hc hF hr').mul (continuous_conj.comp ((hc h2 hr').mul he)))).aestronglyMeasurable
  · refine Eventually.of_forall fun t _ s hs' => (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_conj, norm_exp_ofReal_mul_I, mul_one]
    exact add_le_add (mul_le_mul (hC s hs' t) (hB' s hs' t) (norm_nonneg _)
      ((norm_nonneg _).trans (hC s hs' t))) (mul_le_mul (hA s hs' t) (hD s hs' t)
        (norm_nonneg _) ((norm_nonneg _).trans (hA s hs' t)))
  · refine Eventually.of_forall fun t _ s hs' => pair_deriv ?_ hF hG (hm hs' t)
    simpa [circleMap_zero] using (hasDerivAt_id' s).ofReal_comp.mul_const (cexp (t * I))

private noncomputable def pairMean (F G : ℂ → ℂ) (r : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..2 * π, F (circleMap 0 r t) * conj (G (circleMap 0 r t))

private noncomputable def radial (F : ℂ → ℂ) (z : ℂ) := z * deriv F z

private lemma pairMean_deriv (hF : DifferentiableOn ℂ F (ball 0 1))
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hr : |r| < 1) :
    DifferentiableAt ℝ (pairMean F G) r ∧
      r * deriv (pairMean F G) r = 2 * pairMean (radial F) G r ∧
      r * deriv (pairMean F G) r = 2 * pairMean F (radial G) r := by
  have hm (t : ℝ) : circleMap 0 r t ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_circleMap_zero]
  let A (t : ℝ) := radial F (circleMap 0 r t) * conj (G (circleMap 0 r t))
  let B (t : ℝ) := F (circleMap 0 r t) * conj (radial G (circleMap 0 r t))
  have hc {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) :
      Continuous (fun t => H (circleMap 0 r t)) :=
    hH.continuousOn.comp_continuous (continuous_circleMap _ _) hm
  have ha : Continuous A := ((continuous_circleMap _ _).mul (hc (hF.deriv isOpen_ball))).mul
    (continuous_conj.comp (hc hG))
  have hb : Continuous B := (hc hF).mul (continuous_conj.comp
    ((continuous_circleMap _ _).mul (hc (hG.deriv isOpen_ball))))
  have he : pairMean (radial F) G r = pairMean F (radial G) r := by
    have ht (t : ℝ) : HasDerivAt (fun s => F (circleMap 0 r s) * conj (G (circleMap 0 r s)))
        (I * (A t - B t)) t := by
      convert pair_deriv (hasDerivAt_circleMap 0 r t) hF hG (hm t) using 1
      simp only [A, B, radial, map_mul, conj_I]
      ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht t)
      ((continuous_const.mul (ha.sub hb)).intervalIntegrable (0 : ℝ) (2 * π))
    have hp : circleMap 0 r (2 * π) = circleMap 0 r 0 := by
      simpa using periodic_circleMap 0 r 0
    rw [hp, sub_self, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)] at hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left I_ne_zero)
  have hd := radial_pair_deriv hF hG hr
  refine ⟨hd.differentiableAt, ?_⟩
  suffices e : r * deriv (pairMean F G) r = 2 * pairMean F (radial G) r by
    exact ⟨e.trans (congrArg (2 * ·) he.symm), e⟩
  rw [two_mul]
  conv_rhs => lhs; rw [← he]
  change (r : ℂ) * deriv (fun s => ∫ t in (0 : ℝ)..2 * π,
    F (circleMap 0 s t) * conj (G (circleMap 0 s t))) r =
      (∫ t in (0 : ℝ)..2 * π, A t) + ∫ t in (0 : ℝ)..2 * π, B t
  rw [hd.deriv, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [A, B, radial, circleMap_zero, map_mul, conj_ofReal]
  ring

private lemma pairMean_self (F : ℂ → ℂ) (r : ℝ) :
    (pairMean F F r).re = ∫ t in (0 : ℝ)..2 * π, ‖F (circleMap 0 r t)‖ ^ 2 := by
  simp only [pairMean, mul_conj, normSq_eq_norm_sq, intervalIntegral.integral_ofReal, ofReal_re]

private lemma pairMean_real_deriv (hF : DifferentiableOn ℂ F (ball 0 1))
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hr : |r| < 1) :
    DifferentiableAt ℝ (fun s => (pairMean F G s).re) r ∧
      r * deriv (fun s => (pairMean F G s).re) r = 2 * (pairMean (radial F) G r).re ∧
      r * deriv (fun s => (pairMean F G s).re) r = 2 * (pairMean F (radial G) r).re := by
  obtain ⟨hd, h1, h2⟩ := pairMean_deriv hF hG hr
  have he : HasDerivAt (fun s => (pairMean F G s).re) (deriv (pairMean F G) r).re r :=
    reCLM.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt
  rw [he.deriv]
  refine ⟨he.differentiableAt, ?_, ?_⟩
  · simpa using congrArg Complex.re h1
  · simpa using congrArg Complex.re h2

private lemma radial_mean_bound (hF : DifferentiableOn ℂ F (ball 0 1))
    {b : ℝ} (h : ∀ z ∈ ball (0 : ℂ) 1,
      4 * ‖deriv F z‖ ^ 2 ≤ b / (1 - ‖z‖) ^ 2 * ‖F z‖ ^ 2)
    (hr : 0 < r) (hr1 : r < 1) :
    4 * (pairMean (radial F) (radial F) r).re ≤
      r ^ 2 * (b / (1 - r) ^ 2) * (pairMean F F r).re := by
  rw [pairMean_self, pairMean_self, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hm (t : ℝ) : circleMap 0 r t ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]
  have hc := hF.continuousOn.comp_continuous (continuous_circleMap _ _) hm
  have hd := (hF.deriv isOpen_ball).continuousOn.comp_continuous (continuous_circleMap _ _) hm
  have he : Continuous (fun t => radial F (circleMap 0 r t)) := (continuous_circleMap _ _).mul hd
  refine intervalIntegral.integral_mono_on (by positivity)
    ((continuous_const.mul (he.norm.pow 2)).intervalIntegrable _ _)
    ((continuous_const.mul (hc.norm.pow 2)).intervalIntegrable _ _) fun t _ => ?_
  have ht := h _ (hm t)
  rw [norm_circleMap_zero, abs_of_pos hr] at ht
  rw [radial, norm_mul, norm_circleMap_zero, abs_of_pos hr, mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg r)]

private lemma growth_comparison {P J : ℝ → ℝ} {b R : ℝ} (hb : 0 ≤ b)
    (hR : 0 ≤ R) (hR1 : R < 1) (h0 : J 0 = 0)
    (hp : ∀ r ∈ Icc 0 R, DifferentiableAt ℝ P r)
    (hj : ∀ r ∈ Icc 0 R, DifferentiableAt ℝ J r)
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ P r)
    (h1 : ∀ r ∈ Ioo 0 R, r * deriv P r = J r)
    (h2 : ∀ r ∈ Ioo 0 R, deriv J r ≤ r * (b / (1 - r) ^ 2) * P r) :
    P R ≤ (1 - R) ^ (-b) * P 0 := by
  have hd (c : ℝ) (r : ℝ) (hr : r ∈ Icc 0 R) :
      HasDerivAt (fun t => (1 - t) ^ c) (-c * (1 - r) ^ c / (1 - r)) r := by
    have hnz := (sub_pos.mpr (hr.2.trans_lt hR1)).ne'
    have ht := ((hasDerivAt_id' r).const_sub 1).rpow_const (p := c) (Or.inl hnz)
    rw [Real.rpow_sub_one hnz] at ht
    simpa only [neg_one_mul, mul_div_assoc] using ht
  have anti {Q : ℝ → ℝ} (hq : ∀ r ∈ Icc 0 R, DifferentiableAt ℝ Q r)
      (hm : ∀ r ∈ Ioo 0 R, deriv Q r ≤ 0) : AntitoneOn Q (Icc 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun r hr => (hq r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hq r (interior_subset hr)).differentiableWithinAt
    · rwa [interior_Icc]
  let W (t : ℝ) := (1 - t) ^ (-b) * (J t - b * t * P t / (1 - t))
  have hw (r : ℝ) (hr : r ∈ Icc 0 R) := (hd (-b) r hr).mul ((hj r hr).hasDerivAt.sub
    ((((hasDerivAt_id' r).const_mul b).mul (hp r hr).hasDerivAt).div
      ((hasDerivAt_id' r).const_sub 1) (sub_pos.mpr (hr.2.trans_lt hR1)).ne'))
  have hW : AntitoneOn W (Icc 0 R) := by
    refine anti (fun r hr => (hw r hr).differentiableAt) ?_
    intro r hr
    have hs := sub_pos.mpr (hr.2.trans hR1)
    have he := (hw r (Ioo_subset_Icc_self hr)).deriv
    change deriv W r = _ at he
    rw [he]
    have ht : deriv J r ≤ b * (1 + b * r) / (1 - r) ^ 2 * P r := by
      refine (h2 r hr).trans (mul_le_mul_of_nonneg_right ?_ (hn r hr))
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right (hr.2.trans hR1).le hb,
        mul_nonneg (sq_nonneg b) hr.1.le]
    simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply]
    rw [← h1 r hr]
    convert mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hs.le (-b)) (sub_nonpos.mpr ht)
      using 1
    field_simp
    ring
  have hQ : AntitoneOn (fun t => (1 - t) ^ b * P t) (Icc 0 R) := by
    refine anti (fun r hr => ((hd b r hr).mul (hp r hr).hasDerivAt).differentiableAt) ?_
    intro r hr
    have hs := sub_pos.mpr (hr.2.trans hR1)
    have hle := hW (left_mem_Icc.mpr hR) (Ioo_subset_Icc_self hr) hr.1.le
    simp only [W, h0, mul_zero, zero_mul, zero_div, sub_zero] at hle
    have hx := nonpos_of_mul_nonpos_right hle (Real.rpow_pos_of_pos hs (-b))
    rw [← h1 r hr] at hx
    have he := ((hd b r (Ioo_subset_Icc_self hr)).mul
      (hp r (Ioo_subset_Icc_self hr)).hasDerivAt).deriv
    change deriv (fun t => (1 - t) ^ b * P t) r = _ at he
    rw [he]
    apply nonpos_of_mul_nonpos_right _ hr.1
    convert mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hs.le b) hx using 1
    field_simp
    ring
  have hle := hQ (left_mem_Icc.mpr hR) (right_mem_Icc.mpr hR) hR
  simpa [Real.rpow_neg (sub_pos.mpr hR1).le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos
    (sub_pos.mpr hR1) b)] using hle

/-- Let `F` be holomorphic on the open unit disk and `b ≥ 0`. If
`4‖F'(z)‖² ≤ b‖F(z)‖² / (1 - ‖z‖)²` throughout that disk, then for `0 ≤ R < 1` the circular
mean of `‖F‖²` about zero at radius `R` is at most `(1 - R)^(-b) ‖F(0)‖²`. -/
theorem circleAverage_norm_sq_le_of_deriv (hF : DifferentiableOn ℂ F (ball 0 1))
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ z ∈ ball (0 : ℂ) 1,
      4 * ‖deriv F z‖ ^ 2 ≤ b / (1 - ‖z‖) ^ 2 * ‖F z‖ ^ 2)
    {R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) :
    circleAverage (fun z => ‖F z‖ ^ 2) 0 R ≤ (1 - R) ^ (-b) * ‖F 0‖ ^ 2 := by
  let P (s : ℝ) := (pairMean F F s).re
  let J (s : ℝ) := 2 * (pairMean (radial F) F s).re
  have hrf : DifferentiableOn ℂ (radial F) (ball 0 1) :=
    differentiableOn_id.mul (hF.deriv isOpen_ball)
  have hr {s : ℝ} (hs : s ∈ Icc 0 R) : |s| < 1 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans_lt hR1
  have hd (s : ℝ) (hs : s ∈ Icc 0 R) :=
    (pairMean_real_deriv hrf hF (hr hs)).1.hasDerivAt.const_mul 2
  have h0 : J 0 = 0 := by simp [J, pairMean, radial, circleMap_zero]
  have hle : P R ≤ (1 - R) ^ (-b) * P 0 := by
    refine growth_comparison hb hR hR1 h0 (fun s hs => (pairMean_real_deriv hF hF (hr hs)).1)
      (fun s hs => (hd s hs).differentiableAt) ?_ ?_ ?_
    · intro s _
      rw [show P s = _ from pairMean_self F s]
      exact intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
    · exact fun s hs => (pairMean_real_deriv hF hF (hr (Ioo_subset_Icc_self hs))).2.1
    · intro s hs
      have hs' := Ioo_subset_Icc_self hs
      have he := (pairMean_real_deriv hrf hF (hr hs')).2.2
      have hJ : s * deriv J s = 4 * (pairMean (radial F) (radial F) s).re := by
        unfold J
        rw [(hd s hs').deriv]
        linarith
      apply le_of_mul_le_mul_left _ hs.1
      rw [hJ]
      unfold P
      convert radial_mean_bound hF h hs.1 (hs.2.trans hR1) using 1
      ring
  unfold P at hle
  rw [pairMean_self, pairMean_self] at hle
  simp only [circleMap_zero, ofReal_zero, zero_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hle
  rw [circleAverage_def, smul_eq_mul, inv_mul_le_iff₀ (by positivity : 0 < 2 * π)]
  simpa only [circleMap_zero, mul_left_comm (2 * π)] using hle

end Complex
