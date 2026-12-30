/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Polynomial.Basic
public import MathlibExt.Analysis.Complex.ResidueTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Half-plane residues of rational Fourier integrals

The negative Fourier phase decays below the real axis for positive frequencies and above it for
negative frequencies. We use one-sided improper limits, which need not be Lebesgue integrals.
-/

open Asymptotics Bornology Filter MeasureTheory Metric Polynomial Set Topology
open scoped Real

public section

namespace Complex

private theorem quotient_bound {A B : ℂ[X]} {m : ℕ} (h : (A * X ^ m).degree ≤ B.degree) :
    ∃ C > 0, ∀ᶠ z : ℂ in cobounded ℂ, ‖A.eval z / B.eval z‖ ≤ C / ‖z‖ ^ m := by
  obtain ⟨C, hC, hb⟩ := (Polynomial.isBigO_cobounded_of_degree_le h).exists_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb.bound, eventually_cobounded_le_norm (1 : ℝ) (E := ℂ)] with z hz hn
  rw [eval_mul, eval_pow, eval_X, norm_mul, norm_pow] at hz
  rw [norm_div, le_div_iff₀ (pow_pos (by linarith : 0 < ‖z‖) m)]
  by_cases hB : B.eval z = 0
  · simp [hB, hC.le]
  · rw [div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.mpr hB)]
    exact hz

private theorem degree_gap {a b : WithBot ℕ} (h : a < b) : a + 1 ≤ b := by
  cases a <;> cases b <;> first
    | exact WithBot.coe_le_coe.mpr (Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp h))
    | simp_all

private theorem derivative_degree_bound {P Q : ℂ[X]} (hd : P.degree < Q.degree) :
    ((P.derivative * Q - P * Q.derivative) * X ^ 2).degree ≤ (Q ^ 2).degree := by
  have hder (A : ℂ[X]) : A.derivative.degree + 1 ≤ A.degree := by
    by_cases hA : A = 0
    · simp [hA]
    · exact degree_gap (degree_derivative_lt hA)
  rw [degree_mul_X_pow, degree_pow, two_nsmul]
  calc
    _ ≤ max (P.derivative.degree + Q.degree) (P.degree + Q.derivative.degree) + (1 + 1) := by
      apply add_le_add_left
      simpa only [degree_mul] using degree_sub_le (P.derivative * Q) (P * Q.derivative)
    _ ≤ _ := by
      rw [max_add]
      apply max_le
      · calc
          _ = (P.derivative.degree + 1 + 1) + Q.degree := by ac_rfl
          _ ≤ _ := add_le_add_left ((add_le_add_left (hder P) 1).trans (degree_gap hd)) _
      · calc
          _ = (P.degree + 1) + (Q.derivative.degree + 1) := by ac_rfl
          _ ≤ _ := add_le_add (degree_gap hd) (hder Q)

private theorem integrable_real_quotient {A B : ℂ[X]} (hd : (A * X ^ 2).degree ≤ B.degree)
    (hn : ∀ x : ℝ, B.eval (x : ℂ) ≠ 0) :
    Integrable (fun x : ℝ => A.eval (x : ℂ) / B.eval (x : ℂ)) := by
  have hcA (p : ℂ[X]) : Continuous fun x : ℝ => p.eval (x : ℂ) :=
    continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt (x : ℂ)).comp_ofReal.continuousAt
  have hc := (hcA A).div (hcA B) hn
  obtain ⟨C, hC, hb⟩ := quotient_bound hd
  obtain ⟨M, -, hM⟩ := hasBasis_cobounded_norm.mem_iff.mp hb
  let S := {x : ℝ | max 1 M ≤ ‖x‖}
  have hs : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  apply integrable_iff_integrableAtFilter_cocompact.mpr
  refine ⟨⟨S, ?_, ?_⟩, hc.locallyIntegrable⟩
  · rw [← Metric.cobounded_eq_cocompact]
    exact eventually_cobounded_le_norm _
  · apply ((integrable_inv_one_add_sq.const_mul (2 * C)).integrableOn).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) hs] with x hx
    have hx' : max 1 M ≤ |x| := hx
    have hx2 : 1 ≤ x ^ 2 := by nlinarith [sq_abs x, le_max_left 1 M]
    have hb' := hM (show M ≤ ‖(x : ℂ)‖ by simpa using (le_max_right 1 M).trans hx')
    refine hb'.trans ?_
    rw [norm_real, Real.norm_eq_abs, sq_abs, ← div_eq_mul_inv,
      div_le_div_iff₀ (by linarith : 0 < x ^ 2) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hx2 hC.le]

private theorem norm_phase (k x : ℝ) : ‖exp (-I * k * (x : ℂ))‖ = 1 := by
  simp [norm_exp, mul_re, mul_im]

/-- **Separate convergence of the two Fourier tails.** For complex polynomials $P,Q$ with
$\deg P<\deg Q$ and $Q(x)\ne0$ for all real $x$, and a real $k\ne0$, the integrals of
$e^{-ikx}P(x)/Q(x)$ on $[-A,0]$ and $[0,B]$ have finite limits as $A,B\to+\infty$ independently.

Source: [V. Ivrii, *Partial Differential Equations* (Appendix 5.2.B, Example 5.2.B.1 and
following paragraph, pp. 193–194) (not read; unverified)][ivrii2021pde]. Separate convergence is
derived here by integration by parts. -/
theorem rationalFourier_halfLine_limits {P Q : ℂ[X]} (hd : P.degree < Q.degree)
    (hn : ∀ x : ℝ, Q.eval (x : ℂ) ≠ 0) {k : ℝ} (hk : k ≠ 0) :
    let f := fun x : ℝ => exp (-I * k * x) * (P.eval (x : ℂ) / Q.eval (x : ℂ))
    ∃ L U : ℂ, Tendsto (fun A : ℝ => ∫ x in -A..0, f x) atTop (𝓝 L) ∧
      Tendsto (fun B : ℝ => ∫ x in 0..B, f x) atTop (𝓝 U) := by
  let c : ℂ := -I * k
  let E (x : ℝ) := exp (c * x)
  let r (x : ℝ) := P.eval (x : ℂ) / Q.eval (x : ℂ)
  let D (x : ℝ) := (P.derivative.eval (x : ℂ) * Q.eval (x : ℂ) -
    P.eval (x : ℂ) * Q.derivative.eval (x : ℂ)) / Q.eval (x : ℂ) ^ 2
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr hk)
  have hE (x : ℝ) : HasDerivAt (fun t => E t / c) (E x) x := by
    have hlin : HasDerivAt (fun z : ℂ => c * z) c (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).const_mul c
    simpa [E, hc] using (hlin.cexp.div_const c).comp_ofReal
  have hr (x : ℝ) : HasDerivAt r (D x) x :=
    ((P.hasDerivAt _).div (Q.hasDerivAt _) (hn x)).comp_ofReal
  have hD : Integrable D := by
    simpa [D] using integrable_real_quotient (derivative_degree_bound hd)
      (fun x => by simpa using pow_ne_zero 2 (hn x))
  have hEc : Continuous E := by dsimp [E]; fun_prop
  have hunit (x : ℝ) : ‖E x‖ = 1 := norm_phase k x
  have hDE : Integrable (fun x => D x * (E x / c)) := by
    apply (hD.norm.div_const ‖c‖).mono'
      (hD.aestronglyMeasurable.mul (hEc.div_const c).aestronglyMeasurable)
    exact ae_of_all _ fun x => by simp [hunit, div_eq_mul_inv]
  have hparts (a b : ℝ) : (∫ x in a..b, E x * r x) =
      r b * (E b / c) - r a * (E a / c) - ∫ x in a..b, D x * (E x / c) := by
    simpa only [mul_comm (r _) (E _)] using intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := b) (fun x _ => hr x) (fun x _ => hE x)
      hD.intervalIntegrable (hEc.intervalIntegrable _ _)
  have hbound {l : Filter ℝ} {t : ℝ → ℝ} (ht : Tendsto (fun x => (t x : ℂ)) l (cobounded ℂ)) :
      Tendsto (fun x => r (t x) * (E (t x) / c)) l (𝓝 0) := by
    have hrat := (Polynomial.isLittleO_cobounded_of_degree_lt hd).tendsto_div_nhds_zero.comp ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [norm_mul, norm_div, hunit, r, Function.comp_def] using
      ((tendsto_zero_iff_norm_tendsto_zero.mp hrat).mul_const (1 / ‖c‖))
  have hpos : Tendsto (fun x : ℝ => (x : ℂ)) atTop (cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp (by simpa using tendsto_abs_atTop_atTop (G := ℝ))
  have hneg : Tendsto (fun x : ℝ => ((-x : ℝ) : ℂ)) atTop (cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp (by simpa using tendsto_abs_atTop_atTop (G := ℝ))
  refine ⟨r 0 * (E 0 / c) - 0 - ∫ x in Iic 0, D x * (E x / c),
    0 - r 0 * (E 0 / c) - ∫ x in Ioi 0, D x * (E x / c), ?_, ?_⟩
  · exact ((tendsto_const_nhds.sub (hbound hneg)).sub
      (intervalIntegral_tendsto_integral_Iic 0 hDE.integrableOn tendsto_neg_atTop_atBot)).congr
        fun A => (hparts (-A) 0).symm
  · exact (((hbound hpos).sub_const _).sub
      (intervalIntegral_tendsto_integral_Ioi 0 hDE.integrableOn tendsto_id)).congr
        fun B => (hparts 0 B).symm

private noncomputable def halfArc (s : ℝ) : Path (s : ℂ) ((-s : ℝ) : ℂ) where
  toFun t := circleMap 0 s (π * t)
  continuous_toFun := (continuous_circleMap 0 s).comp (continuous_const.mul continuous_subtype_val)
  source' := by simp [circleMap]
  target' := by simp [circleMap]

private theorem arc_extend (s : ℝ) :
    EqOn (halfArc s).extend (fun t => circleMap 0 s (π * t)) unitInterval := by
  intro t ht
  rw [Path.extend_apply _ ht]
  rfl

private theorem arc_smooth (s : ℝ) : ContDiffOn ℝ 1 (halfArc s).extend unitInterval :=
  ((contDiff_circleMap 0 s).comp (contDiff_const.mul contDiff_id)).contDiffOn.congr (arc_extend s)

private noncomputable def halfContour (s : ℝ) : Path (s : ℂ) (s : ℂ) :=
  (halfArc s).trans (Path.segment ((-s : ℝ) : ℂ) (s : ℂ))

private theorem contour_regular (s : ℝ) : (halfContour s).IsPiecewiseC1 :=
  (Path.IsPiecewiseC1.of_contDiffOn (arc_smooth s)).trans (Path.isPiecewiseC1_segment _ _)

private noncomputable def angular (f : ℂ → ℂ) (s θ : ℝ) :=
  deriv (circleMap 0 s) θ * f (circleMap 0 s θ)

private theorem arc_integral (f : ℂ → ℂ) (s : ℝ) :
    (∫ᶜ z in halfArc s, f z • ContinuousLinearMap.id ℂ ℂ) = ∫ θ in 0..π, angular f s θ := by
  have hcv := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (angular f s) π
  rw [mul_zero, mul_one] at hcv
  rw [curveIntegral_def, ← hcv, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hd : HasDerivAt (fun u : ℝ => circleMap 0 s (π * u))
      (π • deriv (circleMap 0 s) (π * t)) t := by
    simpa [Function.comp_def] using ((differentiable_circleMap 0 s (π * t)).hasDerivAt).scomp t
      ((hasDerivAt_id t).const_mul π)
  rw [curveIntegralFun_def, derivWithin_congr (arc_extend s) ((arc_extend s) ht),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht), arc_extend s ht]
  simp [angular, real_smul, mul_comm, mul_left_comm]

private theorem diameter_value (s t : ℝ) :
    AffineMap.lineMap ((-s : ℝ) : ℂ) (s : ℂ) t = ((2 * s * t - s : ℝ) : ℂ) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [real_smul, ofReal_sub, ofReal_mul, ofReal_neg, ofReal_one, ofReal_ofNat]
  ring

private theorem contour_geometry {s : ℝ} {z : ℂ} (hz : z ∈ range (halfContour s)) :
    z.im = 0 ∨ ‖z‖ = |s| ∧ 0 ≤ s * z.im := by
  rw [halfContour, Path.trans_range] at hz
  rcases hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · right
    change ‖circleMap 0 s (π * t)‖ = _ ∧ 0 ≤ s * (circleMap 0 s (π * t)).im
    rw [norm_circleMap_zero, circleMap_zero_im, ← mul_assoc]
    have ht : π * t ≤ π := by simpa using mul_le_mul_of_nonneg_left t.2.2 Real.pi_pos.le
    exact ⟨rfl, mul_nonneg (mul_self_nonneg s) (Real.sin_nonneg_of_mem_Icc
      ⟨mul_nonneg Real.pi_pos.le t.2.1, ht⟩)⟩
  · left
    rw [Path.segment_apply, diameter_value, ofReal_im]

private theorem contour_integral (f : ℂ → ℂ) (s : ℝ)
    (hreal : ∀ x : ℝ, ContinuousAt f (x : ℂ))
    (hcirc : ∀ z : ℂ, ‖z‖ = |s| → ContinuousAt f z) :
    (∫ᶜ z in halfContour s, f z • ContinuousLinearMap.id ℂ ℂ) =
      (∫ θ in 0..π, angular f s θ) + ∫ x in -s..s, f (x : ℂ) := by
  have hc : ContinuousOn (fun z => f z • ContinuousLinearMap.id ℂ ℂ) (range (halfContour s)) := by
    intro z hz
    rcases contour_geometry hz with h | ⟨h, -⟩
    · have he : (z.re : ℂ) = z := Complex.ext rfl h.symm
      exact ((he ▸ hreal z.re : ContinuousAt f z).smul continuousAt_const).continuousWithinAt
    · exact ((hcirc z h).smul continuousAt_const).continuousWithinAt
  have hseg : ContDiffOn ℝ 1 (Path.segment ((-s : ℝ) : ℂ) (s : ℂ)).extend unitInterval := by
    refine (ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ => 2 * s * t - s)
      ).contDiffOn.congr fun t ht => ?_
    rw [Path.eqOn_extend_segment _ _ ht, diameter_value]
    rfl
  rw [halfContour, Path.trans_range] at hc
  rw [halfContour, curveIntegral_trans
    (hc.curveIntegrable_of_contDiffOn (arc_smooth s) fun t => Or.inl ⟨t, rfl⟩)
    (hc.curveIntegrable_of_contDiffOn hseg fun t => Or.inr ⟨t, rfl⟩), arc_integral,
    curveIntegral_segment]
  congr 1
  have hv := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun x : ℝ => f (x : ℂ)) (2 * s) (-s)
  rw [mul_zero, zero_add, mul_one, show 2 * s + -s = s by ring] at hv
  rw [← hv, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [diameter_value]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, real_smul,
    sub_eq_add_neg, ofReal_neg, neg_neg, ofReal_mul, ofReal_ofNat]
  ring

private theorem winding_opposite {s : ℝ} {z : ℂ} (hz : s * z.im < 0) :
    windingNumber (halfContour s) z = 0 := by
  let line (t : ℝ) := (t : ℂ) + z.im * I
  have him (t : ℝ) : (line t).im = z.im := by simp [line]
  have hoff : range line ⊆ (range (halfContour s))ᶜ := by
    rintro _ ⟨t, rfl⟩ ht
    rcases contour_geometry ht with h | ⟨-, h⟩
    · rw [him] at h
      simp [h] at hz
    · exact hz.not_ge ((him t) ▸ h)
  have he := eventually_windingNumber_eq_zero (contour_regular s)
  rw [← Metric.cobounded_eq_cocompact] at he
  obtain ⟨M, -, hM⟩ := hasBasis_cobounded_norm.mem_iff.mp he
  have hlarge : M ≤ ‖line M‖ := by simpa [line] using re_le_norm (line M)
  have hzline : z ∈ range line := ⟨z.re, by simp [line]⟩
  exact (windingNumber_eq_of_isPreconnected (contour_regular s)
    (isPreconnected_range (by fun_prop : Continuous line)) hoff ⟨M, rfl⟩ hzline).trans (hM hlarge)

private theorem angular_shift (f : ℂ → ℂ) (s θ : ℝ) :
    angular f s (θ + π) = angular f (-s) θ := by
  have hshift : circleMap 0 s (θ + π) = circleMap 0 (-s) θ := by
    simp [circleMap_zero, add_mul, exp_add]
  simp only [angular, deriv_circleMap, hshift]

private theorem winding_pair {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) (hn : z.im ≠ 0) :
    windingNumber (halfContour R) z + windingNumber (halfContour (-R)) z = 1 := by
  let g (w : ℂ) := (w - z)⁻¹
  have hR := (norm_nonneg z).trans_lt hz
  have hg (w : ℂ) (hw : w ≠ z) : ContinuousAt g w :=
    (continuousAt_id.sub_const z).inv₀ (sub_ne_zero.mpr hw)
  have hreal (x : ℝ) : ContinuousAt g (x : ℂ) := hg _ fun h => hn (h ▸ ofReal_im x)
  have hcirc (w : ℂ) (hw : ‖w‖ = R) : ContinuousAt g w :=
    hg w fun h => hz.ne (h ▸ hw)
  have ha : Continuous (angular g R) := by
    unfold angular
    simp_rw [deriv_circleMap]
    refine ((continuous_circleMap 0 R).mul continuous_const).mul
      (continuous_iff_continuousAt.mpr fun θ => ?_)
    exact (hcirc _ (by simp [abs_of_pos hR])).comp (continuous_circleMap 0 R).continuousAt
  have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := π) (angular g R) π
  simp only [angular_shift, zero_add, ← two_mul] at hshift
  have hsum : (∫ θ in 0..π, angular g R θ) + (∫ θ in 0..π, angular g (-R) θ) = 2 * π * I := by
    rw [hshift, intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable _ _)
      (ha.intervalIntegrable _ _)]
    exact circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr hz)
  have h₁ := contour_integral g R hreal (by simpa only [abs_of_pos hR] using hcirc)
  have h₂ := contour_integral g (-R) hreal (by simpa only [abs_neg, abs_of_pos hR] using hcirc)
  simp only [neg_neg] at h₂
  rw [intervalIntegral.integral_symm (-R) R] at h₂
  unfold windingNumber
  rw [h₁, h₂, ← mul_add]
  refine Eq.trans ?_ (inv_mul_cancel₀ two_pi_I_ne_zero)
  congr 1
  linear_combination hsum

private theorem half_winding {s : ℝ} {z : ℂ} (hz : ‖z‖ < |s|) (hn : z.im ≠ 0) :
    windingNumber (halfContour s) z = if 0 < s * z.im then 1 else 0 := by
  have hs : s ≠ 0 := fun h => by simp [h, not_lt_of_ge (norm_nonneg z)] at hz
  split_ifs with h
  · have hopp := winding_opposite (s := -s) (z := z) (by linarith)
    rcases hs.lt_or_gt with hs' | hs'
    · rw [abs_of_neg hs'] at hz
      have hp := winding_pair hz hn
      exact (congrArg (fun t => windingNumber (halfContour t) z) (neg_neg s)).symm.trans
        (by simpa only [hopp, zero_add] using hp)
    · rw [abs_of_pos hs'] at hz
      simpa [hopp] using winding_pair hz hn
  · exact winding_opposite (lt_of_le_of_ne (le_of_not_gt h) (mul_ne_zero hs hn))

private theorem contour_residues (S : Finset ℂ) (f : ℂ → ℂ) {s : ℝ}
    (hn : ∀ a ∈ S, a.im ≠ 0) (hR : ∀ a ∈ S, ‖a‖ < |s|)
    (hd : ∀ z ∉ S, DifferentiableAt ℂ f z) :
    (2 * π * I)⁻¹ * (∫ᶜ z in halfContour s, f z • ContinuousLinearMap.id ℂ ℂ) =
      ∑ a ∈ S.filter (fun a => 0 < s * a.im), residue f a := by
  classical
  let T := S.filter fun a => 0 < s * a.im
  have hex (a : ℂ) : ∃ r > 0, closedBall a r ⊆ ((S.erase a : Finset ℂ) : Set ℂ)ᶜ :=
    nhds_basis_closedBall.mem_iff.mp ((S.erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (by simp))
  choose r hr hrB using hex
  have hsep {a w : ℂ} (hw : w ∈ S) (hdist : w ∈ closedBall a (r a)) : w = a :=
    by_contra fun h => hrB a hdist (Finset.mem_erase.mpr ⟨h, hw⟩)
  have hcurve : range (halfContour s) ⊆ (S : Set ℂ)ᶜ := by
    intro z hz hzs
    rcases contour_geometry hz with him | ⟨h, -⟩
    · exact hn z hzs him
    · exact (hR z hzs).ne h
  have hsph (a : ℂ) : sphere a |r a| ⊆ (S : Set ℂ)ᶜ := by
    rw [abs_of_pos (hr a)]
    intro w hw hwS
    have he := hsep hwS (sphere_subset_closedBall hw)
    exact (hr a).ne (by simpa [he] using (mem_sphere.mp hw))
  have hhom (z : ℂ) (hz : z ∉ (S : Set ℂ)ᶜ) : windingNumber (halfContour s) z =
      ∑ a ∈ T, windingNumber (circlePath a (r a)) z := by
    have hzS : z ∈ S := not_not.mp hz
    have hcircle (a : ℂ) (_ha : a ∈ T) :
        windingNumber (circlePath a (r a)) z = if z = a then 1 else 0 := by
      split_ifs with he
      · subst a
        exact windingNumber_circlePath_of_mem_ball (mem_ball_self (hr z))
      · exact windingNumber_circlePath_of_notMem_closedBall (hr a).le fun hw => he (hsep hzS hw)
    rw [Finset.sum_congr rfl hcircle, Finset.sum_ite_eq, half_winding (hR z hzS) (hn z hzS)]
    simp [T, hzS]
  have heq := curveIntegral_eq_sum_circleIntegral S.finite_toSet.isClosed.isOpen_compl
    (contour_regular s) hcurve (fun a _ => hsph a) hhom
    (fun z hz => (hd z hz).differentiableWithinAt)
  rw [heq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  refine (residue_eq_circleIntegral (Ω := closedBall a (r a)) ?_ (hr a) Subset.rfl).symm
  exact fun z hz => (hd z fun hzs => hz.2 (hsep hzs hz.1)).differentiableWithinAt

private noncomputable def fourierFn (P Q : ℂ[X]) (k : ℝ) (z : ℂ) :=
  exp (-I * k * z) * (P.eval z / Q.eval z)

private theorem jordan_limit {P Q : ℂ[X]} (hd : P.degree < Q.degree) {k σ : ℝ}
    (hs : |σ| = 1) (hk : k * σ < 0) :
    Tendsto (fun R : ℝ => ∫ θ in 0..π, angular (fourierFn P Q k) (σ * R) θ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := quotient_bound (m := 1)
    (by simpa only [pow_one, degree_mul_X] using degree_gap hd : (P * X ^ 1).degree ≤ Q.degree)
  obtain ⟨M, -, hM⟩ := hasBasis_cobounded_norm.mem_iff.mp hb
  let G (R θ : ℝ) := angular (fourierFn P Q k) (σ * R) θ
  have hmeas (R : ℝ) : Measurable (G R) := by
    simp only [G, angular, fourierFn, deriv_circleMap]
    fun_prop
  have hbound (R : ℝ) (hR : 0 < R) (hRM : M ≤ R) (θ : ℝ) :
      ‖G R θ‖ ≤ C * Real.exp ((k * σ * Real.sin θ) * R) := by
    let z := circleMap 0 (σ * R) θ
    have hz : ‖z‖ = R := by simp [z, abs_mul, hs, abs_of_pos hR]
    have hre : (-I * k * z).re = k * σ * Real.sin θ * R := by
      simp [mul_re, mul_im, z, circleMap_zero_im]
      ring
    have hq : ‖P.eval z / Q.eval z‖ ≤ C / R := by
      simpa only [mem_ofPred_eq, pow_one, hz] using hM (show M ≤ ‖z‖ from hz ▸ hRM)
    change ‖deriv (circleMap 0 (σ * R)) θ * (exp (-I * k * z) * (P.eval z / Q.eval z))‖ ≤ _
    rw [deriv_circleMap]
    change ‖z * I * (exp (-I * k * z) * (P.eval z / Q.eval z))‖ ≤ _
    simp only [norm_mul, norm_I, mul_one, hz, norm_exp, hre]
    calc
      _ = (‖P.eval z / Q.eval z‖ * R) * Real.exp (k * σ * Real.sin θ * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hR).mp hq) (Real.exp_pos _).le
  have hlarge : ∀ᶠ R : ℝ in atTop, 0 < R ∧ M ≤ R := (eventually_gt_atTop 0).and
    (eventually_ge_atTop M)
  have hD := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (μ := volume.restrict (Ioo 0 π)) (F := G) (f := fun _ => (0 : ℂ)) (fun _ => C)
    (.of_forall fun R => (hmeas R).aestronglyMeasurable)
  have hθ := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := π))
  have hlim := hD (by
    filter_upwards [hlarge] with R hR
    filter_upwards [hθ] with θ ht
    have hexp : Real.exp ((k * σ * Real.sin θ) * R) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hk.le
        (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le) hR.1.le)
    exact (hbound R hR.1 hR.2 θ).trans (mul_le_of_le_one_right hC.le hexp))
    (integrableOn_const measure_Ioo_lt_top.ne) (by
      filter_upwards [hθ] with θ ht
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (.of_forall fun R => norm_nonneg (G R θ))
        (hlarge.mono fun R hR => hbound R hR.1 hR.2 θ)
      have hneg := mul_neg_of_neg_of_pos hk (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
      have ht := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
      simpa using ht.const_mul C)
  simpa only [intervalIntegral.integral_of_le Real.pi_pos.le, ← restrict_Ioo_eq_restrict_Ioc,
    integral_zero, G] using hlim

private theorem oriented_limit {P Q : ℂ[X]} (hd : P.degree < Q.degree)
    (hn : ∀ x : ℝ, Q.eval (x : ℂ) ≠ 0) {k σ : ℝ} (hs : |σ| = 1) (hk : k * σ < 0) :
    Tendsto (fun R : ℝ => ∫ x in -(σ * R)..σ * R, fourierFn P Q k (x : ℂ)) atTop
      (𝓝 ((2 * π * I) * ∑ a ∈ Q.roots.toFinset with 0 < σ * a.im,
        residue (fourierFn P Q k) a)) := by
  classical
  let S := Q.roots.toFinset
  let F := fourierFn P Q k
  have hroot (z : ℂ) : z ∈ S ↔ Q.eval z = 0 :=
    Multiset.mem_toFinset.trans (Polynomial.mem_roots (ne_zero_of_degree_gt hd))
  have hnS (z : ℂ) (hz : z ∈ S) (he : z.im = 0) : False :=
    hn z.re (by simpa only [show (z.re : ℂ) = z from Complex.ext rfl he.symm] using (hroot z).mp hz)
  have hdiff (z : ℂ) (hz : z ∉ S) : DifferentiableAt ℂ F z :=
    ((differentiableAt_id.const_mul (-I * k)).cexp).mul
      ((P.hasDerivAt z).differentiableAt.div (Q.hasDerivAt z).differentiableAt
        ((hroot z).not.mp hz))
  have hreal (x : ℝ) : ContinuousAt F (x : ℂ) :=
    (hdiff _ ((hroot _).not.mpr (hn x))).continuousAt
  have hlarge : ∀ᶠ R : ℝ in atTop, ∀ a ∈ S, ‖a‖ < R :=
    S.eventually_all.mpr fun a _ => eventually_gt_atTop ‖a‖
  let V := 2 * π * I * ∑ a ∈ S with 0 < σ * a.im, residue F a
  have hval := (tendsto_const_nhds (x := V)).sub (jordan_limit hd hs hk)
  rw [sub_zero] at hval
  apply hval.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlarge] with R hR hRS
  have hrad : |σ * R| = R := by rw [abs_mul, hs, one_mul, abs_of_pos hR]
  have hcir (z : ℂ) (hz : ‖z‖ = |σ * R|) : ContinuousAt F z :=
    (hdiff z (fun h => (hRS z h).ne (hz.trans hrad))).continuousAt
  have hfilt : S.filter (fun a => 0 < σ * R * a.im) = S.filter (fun a => 0 < σ * a.im) := by
    apply Finset.filter_congr
    intro a _
    rw [mul_right_comm σ R a.im, mul_pos_iff_of_pos_right hR]
  have he := contour_residues S F hnS (s := σ * R) (fun a ha => (hRS a ha).trans_eq hrad.symm) hdiff
  rw [contour_integral F _ hreal hcir, hfilt] at he
  change (2 * π * I) * _ - _ = _
  rw [← he, ← mul_assoc, mul_inv_cancel₀ two_pi_I_ne_zero, one_mul]
  ring

/-- **Half-plane residues of a rational Fourier integral.** Suppose $P,Q$ are complex polynomials,
$\deg P<\deg Q$, and $Q$ has no real zeros. For real $k\ne0$, set
$F(z)=e^{-ikz}P(z)/Q(z)$. The integrals on $[-A,0]$ and $[0,B]$ tend separately to $L$ and $U$.
For $k>0$, $(L+U)/(2\pi)$ is $-i$ times the sum of the residues of $F$ at the distinct zeros of
$Q$ below the real axis; for $k<0$, it is $i$ times the corresponding sum above the real axis.

Source: [V. Ivrii, *Partial Differential Equations* (Appendix 5.2.B, Example 5.2.B.1 and
following paragraph, pp. 193–194) (not read; unverified)][ivrii2021pde]. -/
theorem rationalFourier_halfPlane_residues {P Q : ℂ[X]} (hd : P.degree < Q.degree)
    (hn : ∀ x : ℝ, Q.eval (x : ℂ) ≠ 0) {k : ℝ} (hk : k ≠ 0) :
    let F := fun z : ℂ => exp (-I * k * z) * (P.eval z / Q.eval z)
    ∃ L U : ℂ, Tendsto (fun A : ℝ => ∫ x in -A..0, F (x : ℂ)) atTop (𝓝 L) ∧
      Tendsto (fun B : ℝ => ∫ x in 0..B, F (x : ℂ)) atTop (𝓝 U) ∧
      (0 < k → (L + U) / (2 * π) = -I * ∑ a ∈ Q.roots.toFinset with a.im < 0, residue F a) ∧
      (k < 0 → (L + U) / (2 * π) = I * ∑ a ∈ Q.roots.toFinset with 0 < a.im, residue F a) := by
  obtain ⟨L, U, hL, hU⟩ := rationalFourier_halfLine_limits hd hn hk
  refine ⟨L, U, hL, hU, ?_⟩
  let F := fourierFn P Q k
  have hc : Continuous (fun x : ℝ => F (x : ℂ)) := by
    exact (by fun_prop : Continuous (fun x : ℝ => exp (-I * k * x))).mul
      ((P.continuous.comp continuous_ofReal).div (Q.continuous.comp continuous_ofReal) hn)
  have hdiam : Tendsto (fun R : ℝ => ∫ x in -R..R, F (x : ℂ)) atTop (𝓝 (L + U)) :=
    (hL.add hU).congr fun R => intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R)
  have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  constructor
  · intro hpos
    have he := oriented_limit hd hn (σ := -1) (by norm_num) (by simpa using hpos)
    simp only [neg_one_mul, neg_neg, Left.neg_pos_iff, intervalIntegral.integral_symm (-_) _] at he
    have h := tendsto_nhds_unique hdiam.neg he
    apply (div_eq_iff hpi).mpr
    unfold fourierFn at h
    linear_combination -h
  · intro hneg
    have he := oriented_limit hd hn (σ := 1) (by norm_num) (by simpa using hneg)
    simp only [one_mul] at he
    have h := tendsto_nhds_unique hdiam he
    apply (div_eq_iff hpi).mpr
    unfold fourierFn at h
    linear_combination h

/-- **A fully canceled factor contributes no residue.** Let $P,Q,D$ be complex polynomials with
$D$ not identically zero and $Q(a)\ne0$. For every real $k$, the residue at $a$ of
$e^{-ikz}(DP)(z)/(DQ)(z)$ vanishes, even if $D(a)=0$.

Source: [V. Ivrii, *Partial Differential Equations* (Appendix 5.2.B, Example 5.2.B.1 and
following paragraph, pp. 193–194) (not read; unverified)][ivrii2021pde]. The cancellation clause
is derived here. -/
theorem rationalFourier_residue_of_canceled_factor (P : ℂ[X]) {Q D : ℂ[X]} {a : ℂ}
    (hD : D ≠ 0) (hQ : Q.eval a ≠ 0) (k : ℝ) :
    residue (fun z => exp (-I * k * z) * ((D * P).eval z / (D * Q).eval z)) a = 0 := by
  classical
  let S := D.roots.toFinset.erase a
  have hopen : ∀ᶠ z in 𝓝 a, z ∉ S :=
    S.finite_toSet.isClosed.isOpen_compl.mem_nhds (x := a) (by simp [S])
  have hevent : {z | z ∉ S ∧ Q.eval z ≠ 0} ∈ 𝓝 a :=
    hopen.and (Q.continuous.continuousAt.eventually_ne hQ)
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp hevent
  have hn {z : ℂ} (hz : z ∈ closedBall a r) (hne : z ≠ a) : D.eval z ≠ 0 :=
    fun h => (hb hz).1 (Finset.mem_erase.mpr
      ⟨hne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD).mpr h)⟩)
  have hdiff (A B : ℂ[X]) {z : ℂ} (h : B.eval z ≠ 0) : DifferentiableAt ℂ (fourierFn A B k) z :=
    ((differentiableAt_id.const_mul (-I * k)).cexp).mul
      ((A.hasDerivAt z).differentiableAt.div (B.hasDerivAt z).differentiableAt h)
  change residue (fourierFn (D * P) (D * Q) k) a = 0
  rw [residue_eq_circleIntegral (Ω := closedBall a r) (r := r) _ hr Subset.rfl]
  · have heq : EqOn (fourierFn (D * P) (D * Q) k) (fourierFn P Q k) (sphere a r) := by
      intro z hz
      have hne : z ≠ a := fun h => hr.ne (by simpa [h] using mem_sphere.mp hz)
      simp only [fourierFn, eval_mul, mul_div_mul_left _ _ (hn (sphere_subset_closedBall hz) hne)]
    have hg (z : ℂ) (hz : z ∈ closedBall a r) := hdiff P Q ((hb hz).2)
    rw [circleIntegral.integral_congr hr.le heq,
      circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
        (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
        (fun z hz => hg z (ball_subset_closedBall hz.1)), smul_zero]
  · exact fun z hz => (hdiff (D * P) (D * Q) (by
      rw [eval_mul]; exact mul_ne_zero (hn hz.1 hz.2) (hb hz.1).2)).differentiableWithinAt

end Complex
