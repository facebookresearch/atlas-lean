/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.LogNormJensen
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Meromorphic.FactorizedRational
public import Mathlib.Analysis.Meromorphic.LogDeriv

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# A local estimate for logarithmic derivatives

For `g` meromorphic on `ℂ` with finite meromorphic order at every point, `LogDerivIntegral` bounds
the integral of `log⁺ ‖g' / g‖` over `‖z‖ ≤ S`, `S ≥ 0`, by `C * (1 + log (1 + I + n))`. Here `C`
depends only on `S`, and on `‖z‖ ≤ S + 2`, `I` is the integral of `|log ‖g‖|` and `n` counts the
zeros and poles of `g` with multiplicity.
-/

public section

open MeasureTheory Metric Real Set Filter Topology MeromorphicOn InnerProductSpace

namespace ValueDistribution

/-- If `h` is analytic without zeros on the closed disc of radius `R > 0` about `0`, then for
`‖w‖ < R` the norm of the logarithmic derivative of `h` at `w` is at most `2 * R / (R - ‖w‖) ^ 2`
times the average of `|log ‖h‖|` over the boundary circle. -/
theorem norm_logDeriv_le_circleAverage {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ h (closedBall 0 R)) (hne : ∀ u ∈ closedBall (0 : ℂ) R, h u ≠ 0) {w : ℂ}
    (hw : ‖w‖ < R) :
    ‖logDeriv h w‖ ≤ 2 * R / (R - ‖w‖) ^ 2 *
      circleAverage (fun ζ ↦ |Real.log ‖h ζ‖|) 0 R := by
  have habsR : |R| = R := abs_of_pos hR
  let H : ℂ → ℝ := fun ζ ↦ Real.log ‖h ζ‖
  have hHh : HarmonicOnNhd H (closedBall 0 R) := fun x hx ↦
    (hh x hx).harmonicAt_log_norm (hne x hx)
  have hHc : ContinuousOn H (sphere 0 R) := fun x hx ↦
    ((hHh x (sphere_subset_closedBall hx)).1.continuousAt).continuousWithinAt
  have hHi : CircleIntegrable H 0 R := hHc.circleIntegrable hR.le
  have hHi' : CircleIntegrable (fun ζ ↦ (H ζ : ℂ)) 0 R :=
    (Complex.continuous_ofReal.comp_continuousOn hHc).circleIntegrable hR.le
  let Φ : ℂ → ℂ := fun w ↦ circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (H ζ : ℂ)) 0 R
  let Φ' : ℂ → ℂ := fun w ↦ circleAverage (fun ζ ↦ (2 * ζ / (ζ - w) ^ 2) • (H ζ : ℂ)) 0 R
  have hsph {w : ℂ} (hw : ‖w‖ < R) : w ∉ sphere (0 : ℂ) |R| := by
    rw [habsR, mem_sphere_zero_iff_norm]
    exact hw.ne
  have hΦ {w : ℂ} (hw : ‖w‖ < R) : HasDerivAt Φ (Φ' w) w :=
    hasDerivAt_circleAverage_herglotzRieszKernel_smul hHi' (hsph hw)
  have hre {w : ℂ} (hw : ‖w‖ < R) : (Φ w).re = H w := by
    have h1 := re_circleAverage_herglotzRieszKernel_smul hHi (hsph hw)
    have h2 := hHh.circleAverage_re_herglotzRieszKernel_smul (w := w) (by simpa using hw)
    exact h1.trans h2
  -- `h * exp (-Φ)` has constant modulus, hence vanishing derivative
  let k : ℂ → ℂ := fun w ↦ h w * Complex.exp (-Φ w)
  have hk {w : ℂ} (hw : ‖w‖ < R) : HasDerivAt k
      (deriv h w * Complex.exp (-Φ w) + h w * (Complex.exp (-Φ w) * (-Φ' w))) w := by
    have hwb : w ∈ closedBall (0 : ℂ) R := by simpa using hw.le
    exact ((hh w hwb).differentiableAt.hasDerivAt).mul (hΦ hw).fun_neg.cexp
  have hk1 {w : ℂ} (hw : ‖w‖ < R) : ‖k w‖ = 1 := by
    have hwb : w ∈ closedBall (0 : ℂ) R := by simpa using hw.le
    have h1 : 0 < ‖h w‖ := norm_pos_iff.2 (hne w hwb)
    simp only [k, norm_mul, Complex.norm_exp, Complex.neg_re, hre hw, H]
    rw [Real.exp_neg, Real.exp_log h1, mul_inv_cancel₀ h1.ne']
  have hball : ∀ᶠ z in 𝓝 w, ‖z‖ < R := (isOpen_lt continuous_norm continuous_const).mem_nhds hw
  have hloc : ∀ᶠ y in 𝓝 w, k y = k w := by
    refine Complex.eventually_eq_of_isLocalMax_norm
      (hball.mono fun z hz ↦ (hk hz).differentiableAt) ?_
    filter_upwards [hball] with z hz
    simp only [Function.comp_apply, hk1 hz, hk1 hw, le_refl]
  have hk0 : deriv h w * Complex.exp (-Φ w) + h w * (Complex.exp (-Φ w) * (-Φ' w)) = 0 :=
    (hk hw).unique ((hasDerivAt_const w (k w)).congr_of_eventuallyEq hloc)
  have hwb : w ∈ closedBall (0 : ℂ) R := by simpa using hw.le
  have hlog : logDeriv h w = Φ' w := by
    rw [logDeriv_apply, div_eq_iff (hne w hwb)]
    have h1 : (deriv h w - Φ' w * h w) * Complex.exp (-Φ w) = 0 := by
      linear_combination hk0
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (Complex.exp_ne_zero _))
  rw [hlog]
  have hd : 0 < R - ‖w‖ := sub_pos.2 hw
  have h2 : ‖Φ' w‖ ≤ circleAverage (fun ζ ↦ ‖(2 * ζ / (ζ - w) ^ 2) • (H ζ : ℂ)‖) 0 R :=
    norm_circleAverage_le_circleAverage_norm
  refine h2.trans ?_
  have habs : CircleIntegrable (fun ζ ↦ |Real.log ‖h ζ‖|) 0 R := hHi.abs
  have h3 : circleAverage (fun ζ ↦ 2 * R / (R - ‖w‖) ^ 2 * |Real.log ‖h ζ‖|) 0 R =
      2 * R / (R - ‖w‖) ^ 2 * circleAverage (fun ζ ↦ |Real.log ‖h ζ‖|) 0 R := by
    have := circleAverage_fun_smul (a := 2 * R / (R - ‖w‖) ^ 2)
      (f := fun ζ ↦ |Real.log ‖h ζ‖|) (c := 0) (R := R)
    simpa only [smul_eq_mul] using this
  rw [← h3]
  refine circleAverage_mono ?_ (habs.const_mul _) fun ζ hζ ↦ ?_
  · have h5 : CircleIntegrable (fun ζ ↦ (2 * ζ / (ζ - w) ^ 2) • (H ζ : ℂ)) 0 R := by
      refine hHi'.continuousOn_smul (g := fun ζ : ℂ ↦ 2 * ζ / (ζ - w) ^ 2) ?_
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun ζ hζ ↦ ?_
      refine pow_ne_zero 2 (sub_ne_zero.2 ?_)
      rintro rfl
      exact hsph hw hζ
    exact IntervalIntegrable.norm h5
  · rw [habsR, mem_sphere_zero_iff_norm] at hζ
    have h4 : R - ‖w‖ ≤ ‖ζ - w‖ := by
      have := norm_sub_norm_le ζ w
      rwa [hζ] at this
    rw [smul_eq_mul, norm_mul, norm_div, norm_mul, norm_pow, hζ, Complex.norm_real,
      Real.norm_eq_abs]
    simp only [Complex.norm_ofNat]
    gcongr

-- The circle average of `|log ‖· - u‖|` over the boundary of a disc containing `u`.
theorem circleAverage_abs_log_norm_sub_le {R : ℝ} (hR : 0 < R) {u : ℂ}
    (hu : u ∈ closedBall (0 : ℂ) R) :
    circleAverage (fun ζ ↦ |Real.log ‖ζ - u‖|) 0 R ≤ 2 * log⁺ (2 * R) - Real.log R := by
  have habsR : |R| = R := abs_of_pos hR
  have h0 : CircleIntegrable (fun ζ ↦ Real.log ‖ζ - u‖) 0 R := by
    refine MeromorphicOn.circleIntegrable_log_norm ?_
    exact fun z _ ↦ by fun_prop
  have h1 : circleAverage (fun ζ ↦ Real.log ‖ζ - u‖) 0 R = Real.log R :=
    circleAverage_log_norm_sub_const_of_mem_closedBall (by rwa [habsR])
  have h2 : circleAverage (fun ζ ↦ 2 * log⁺ (2 * R) - Real.log ‖ζ - u‖) 0 R =
      2 * log⁺ (2 * R) - Real.log R := by
    have h3 := circleAverage_sub (circleIntegrable_const (2 * log⁺ (2 * R)) 0 R) h0
    rw [circleAverage_const, h1] at h3
    exact h3
  rw [← h2]
  refine circleAverage_mono h0.abs ((circleIntegrable_const _ 0 R).sub h0) fun ζ hζ ↦ ?_
  rw [habsR, mem_sphere_zero_iff_norm] at hζ
  rw [mem_closedBall_zero_iff] at hu
  have h3 : Real.log ‖ζ - u‖ ≤ log⁺ (2 * R) := by
    refine (le_max_right _ _).trans (Real.posLog_le_posLog (by linarith [norm_nonneg (ζ - u)]) ?_)
    refine (norm_sub_le _ _).trans ?_
    linarith
  have h4 : 0 ≤ log⁺ (2 * R) := Real.posLog_nonneg
  rcases abs_cases (Real.log ‖ζ - u‖) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h5] <;> linarith

-- **Pointwise bound for the logarithmic derivative** of a meromorphic function in a disc.
theorem ae_norm_logDeriv_le {g : ℂ → ℂ} (hg : Meromorphic g)
    (hord : ∀ z, meromorphicOrderAt g z ≠ ⊤) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R),
      ‖logDeriv g z‖ ≤ (∑ u ∈ suppBall (divisor g univ) R,
        |(divisor g univ u : ℝ)| * ‖z - u‖⁻¹) + 2 * R / (R - ‖z‖) ^ 2 *
          (circleAverage (fun ζ ↦ |Real.log ‖g ζ‖|) 0 R +
            (∑ u ∈ suppBall (divisor g univ) R, |(divisor g univ u : ℝ)|) *
              (2 * log⁺ (2 * R) - Real.log R)) := by
  have habsR : |R| = R := abs_of_pos hR
  have hgU : MeromorphicOn g (closedBall 0 R) := fun z _ ↦ hg z
  have hfin := (divisor g (closedBall 0 R)).finiteSupport (isCompact_closedBall 0 R)
  obtain ⟨h, hh, hne, heq⟩ := hgU.extract_zeros_poles (fun u ↦ hord u) hfin
  have hne' : ∀ u ∈ closedBall (0 : ℂ) R, h u ≠ 0 := fun u hu ↦ hne ⟨u, hu⟩
  set Z := suppBall (divisor g univ) R with hZ
  have hdiv (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) R) :
      divisor g (closedBall 0 R) u = divisor g univ u := by
    rw [divisor_apply hgU hu, divisor_apply (fun z _ ↦ hg z) (mem_univ u)]
  have hsupp : (divisor g (closedBall 0 R)).support ⊆ Z := by
    intro u hu
    have h1 : u ∈ closedBall (0 : ℂ) R := (divisor g (closedBall 0 R)).supportWithinDomain hu
    rw [Function.mem_support, hdiv u h1] at hu
    rw [Finset.mem_coe, hZ, mem_suppBall hR.le]
    exact ⟨by simpa using h1, hu⟩
  have hZb (u : ℂ) (hu : u ∈ Z) : u ∈ closedBall (0 : ℂ) R := by
    rw [hZ, mem_suppBall hR.le] at hu
    simpa using hu.1
  -- the average of `|log ‖h‖|` over the boundary circle
  have hlogeq := MeromorphicOn.extract_zeros_poles_log hne heq
  have hgi : CircleIntegrable (fun ζ ↦ |Real.log ‖g ζ‖|) 0 R := by
    have h1 : CircleIntegrable (fun ζ ↦ Real.log ‖g ζ‖) 0 R :=
      MeromorphicOn.circleIntegrable_log_norm fun z _ ↦ hg z
    exact h1.abs
  have hui (u : ℂ) : CircleIntegrable (fun ζ ↦ |Real.log ‖ζ - u‖|) 0 R := by
    have h1 : CircleIntegrable (fun ζ ↦ Real.log ‖ζ - u‖) 0 R := by
      refine MeromorphicOn.circleIntegrable_log_norm ?_
      exact fun z _ ↦ by fun_prop
    exact h1.abs
  have havg : circleAverage (fun ζ ↦ |Real.log ‖h ζ‖|) 0 R ≤
      circleAverage (fun ζ ↦ |Real.log ‖g ζ‖|) 0 R +
        (∑ u ∈ Z, |(divisor g univ u : ℝ)|) * (2 * log⁺ (2 * R) - Real.log R) := by
    have hhi : CircleIntegrable (fun ζ ↦ |Real.log ‖h ζ‖|) 0 R := by
      have h1 : CircleIntegrable (fun ζ ↦ Real.log ‖h ζ‖) 0 R :=
        MeromorphicOn.circleIntegrable_log_norm fun z hz ↦
          (hh z (sphere_subset_closedBall (by rwa [habsR] at hz))).meromorphicAt
      exact h1.abs
    let Q : ℂ → ℝ := fun ζ ↦ |Real.log ‖g ζ‖| +
      ∑ u ∈ Z, |(divisor g univ u : ℝ)| * |Real.log ‖ζ - u‖|
    have hui' (u : ℂ) : CircleIntegrable (fun ζ ↦ |(divisor g univ u : ℝ)| *
        |Real.log ‖ζ - u‖|) 0 R := (hui u).const_mul _
    have hsumi : CircleIntegrable (fun ζ ↦ ∑ u ∈ Z, |(divisor g univ u : ℝ)| *
        |Real.log ‖ζ - u‖|) 0 R := CircleIntegrable.fun_sum _ fun u _ ↦ hui' u
    have hQi : CircleIntegrable Q 0 R := hgi.add hsumi
    have hQ : circleAverage Q 0 R = circleAverage (fun ζ ↦ |Real.log ‖g ζ‖|) 0 R +
        ∑ u ∈ Z, |(divisor g univ u : ℝ)| * circleAverage (fun ζ ↦ |Real.log ‖ζ - u‖|) 0 R := by
      have h1 := circleAverage_add hgi hsumi
      refine h1.trans ?_
      congr 1
      rw [circleAverage_fun_sum fun u _ ↦ hui' u]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have h2 := circleAverage_fun_smul (a := |(divisor g univ u : ℝ)|)
        (f := fun ζ ↦ |Real.log ‖ζ - u‖|) (c := 0) (R := R)
      simpa only [smul_eq_mul] using h2
    -- `|log ‖h‖| ≤ Q` away from a discrete set
    have hle : ∀ᶠ ζ in codiscreteWithin (sphere (0 : ℂ) |R|), |Real.log ‖h ζ‖| ≤ Q ζ := by
      have h1 : codiscreteWithin (sphere (0 : ℂ) |R|) ≤ codiscreteWithin (closedBall (0 : ℂ) R) :=
        codiscreteWithin_mono (by rw [habsR]; exact sphere_subset_closedBall)
      filter_upwards [h1 hlogeq] with ζ hζ
      have h2 : (∑ᶠ u, (divisor g (closedBall 0 R) u * Real.log ‖ζ - u‖) : ℝ) =
          ∑ u ∈ Z, (divisor g univ u : ℝ) * Real.log ‖ζ - u‖ := by
        rw [finsum_eq_sum_of_support_subset (s := Z)]
        · exact Finset.sum_congr rfl fun u hu ↦ by rw [hdiv u (hZb u hu)]
        · intro u hu
          refine hsupp ?_
          rw [Function.mem_support] at hu ⊢
          intro h3
          exact hu (by rw [h3, Int.cast_zero, zero_mul])
      have h3 : Real.log ‖g ζ‖ = (∑ u ∈ Z, (divisor g univ u : ℝ) * Real.log ‖ζ - u‖) +
          Real.log ‖h ζ‖ := by
        have h4 := hζ
        simp only [Pi.add_apply] at h4
        rw [h4, ← h2]
        congr 1
        rw [finsum_apply (by
          refine hfin.subset fun u hu ↦ ?_
          rw [Function.mem_support] at hu ⊢
          intro h3
          refine hu ?_
          ext z
          simp [h3])]
      have h4 : Real.log ‖h ζ‖ = Real.log ‖g ζ‖ -
          ∑ u ∈ Z, (divisor g univ u : ℝ) * Real.log ‖ζ - u‖ := by linarith
      rw [h4]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun u _ ↦ abs_mul _ _
    have hle' : circleAverage (fun ζ ↦ |Real.log ‖h ζ‖|) 0 R ≤ circleAverage Q 0 R := by
      have h1 : circleAverage (fun ζ ↦ |Real.log ‖h ζ‖|) 0 R =
          circleAverage (fun ζ ↦ min |Real.log ‖h ζ‖| (Q ζ)) 0 R := by
        refine circleAverage_congr_codiscreteWithin ?_ hR.ne'
        filter_upwards [hle] with ζ hζ
        exact (min_eq_left hζ).symm
      rw [h1]
      refine circleAverage_mono ?_ hQi fun ζ _ ↦ min_le_right _ _
      exact ⟨Integrable.inf hhi.1 hQi.1, Integrable.inf hhi.2 hQi.2⟩
    refine hle'.trans ?_
    rw [hQ, Finset.sum_mul]
    gcongr with u hu
    exact circleAverage_abs_log_norm_sub_le hR (hZb u hu)
  -- the logarithmic derivative of the product
  set φ : ℂ → ℂ := ∏ᶠ u, (· - u) ^ divisor g (closedBall 0 R) u with hφ
  have hU : IsOpen (ball (0 : ℂ) R) := isOpen_ball
  have hbU : ball (0 : ℂ) R ⊆ closedBall 0 R := ball_subset_closedBall
  have hfacM (u : ℂ) : MeromorphicOn (fun z : ℂ ↦ z - u) (ball 0 R) := fun z _ ↦ by fun_prop
  have hfacO (u : ℂ) : ∀ x ∈ ball (0 : ℂ) R, meromorphicOrderAt (fun z : ℂ ↦ z - u) x ≠ ⊤ := by
    intro x _
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (by fun_prop)]
    have h1 : ∀ᶠ y in 𝓝[≠] x, y ≠ u := by
      rcases eq_or_ne x u with rfl | hxu
      · exact self_mem_nhdsWithin
      · exact eventually_ne_nhdsWithin hxu
    exact h1.mono fun y hy ↦ sub_ne_zero.2 hy
  have hφM : MeromorphicOn φ (ball 0 R) :=
    (Function.FactorizedRational.meromorphicNFOn _ _).meromorphicOn
  have hφO : ∀ x ∈ ball (0 : ℂ) R, meromorphicOrderAt φ x ≠ ⊤ := fun x _ ↦
    Function.FactorizedRational.meromorphicOrderAt_ne_top _
  have hhM : MeromorphicOn h (ball 0 R) := fun z hz ↦ (hh z (hbU hz)).meromorphicAt
  have hhO : ∀ x ∈ ball (0 : ℂ) R, meromorphicOrderAt h x ≠ ⊤ := by
    intro x hx
    rw [(hh x (hbU hx)).meromorphicOrderAt_eq,
      (hh x (hbU hx)).analyticOrderAt_eq_zero.2 (hne' x (hbU hx))]
    simp
  have e0 : g =ᶠ[codiscreteWithin (ball (0 : ℂ) R)] φ * h := codiscreteWithin_mono hbU heq
  have e1 : deriv g =ᶠ[codiscreteWithin (ball (0 : ℂ) R)] deriv (φ * h) :=
    e0.codiscreteWithin_deriv hU
  have e2 := hφM.logDeriv_mul_eventuallyEq hhM hφO hhO
  have e3 := MeromorphicOn.logDeriv_finprod_zpow_eventuallyEq (F := fun u z ↦ z - u)
    (d := divisor g (closedBall 0 R)) hfin hfacM hfacO
  have e4 : ∀ᶠ z in codiscreteWithin (ball (0 : ℂ) R), logDeriv g z =
      (∑ u ∈ Z, (divisor g univ u : ℂ) * (z - u)⁻¹) + logDeriv h z := by
    filter_upwards [e0, e1, e2, e3] with z h0 h1 h2 h3
    have h4 : logDeriv g z = logDeriv (φ * h) z := by
      rw [logDeriv_apply, logDeriv_apply, h0, h1]
    rw [h4, h2, Pi.add_apply]
    congr 1
    refine h3.trans ?_
    rw [finsum_eq_sum_of_support_subset (s := Z)]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hdiv u (hZb u hu), zsmul_eq_mul, logDeriv_apply]
      congr 1
      simp [div_eq_mul_inv]
    · intro u hu
      refine hsupp ?_
      rw [Function.mem_support] at hu ⊢
      intro h5
      exact hu (by rw [h5, zero_smul])
  have e5 := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) measurableSet_ball e4
  filter_upwards [e5, ae_restrict_mem measurableSet_ball] with z hz hzR
  have hzR' : ‖z‖ < R := by simpa using hzR
  have hd : 0 < R - ‖z‖ := sub_pos.2 hzR'
  rw [hz]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_intCast]
  · refine (norm_logDeriv_le_circleAverage hR hh hne' hzR').trans ?_
    exact mul_le_mul_of_nonneg_left havg (by positivity)

end ValueDistribution
