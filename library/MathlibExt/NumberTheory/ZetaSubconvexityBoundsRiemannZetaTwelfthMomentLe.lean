/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.NumberTheory.ZetaSubconvexityBoundsTwelfthMomentLog

/-!
# Twelfth moment of the Riemann zeta function on the critical line

Derives the `T ^ (2 + ε)` form of the twelfth moment bound on the critical line from the stronger
logarithmic bound `MetaMathlibExt.riemannZeta_twelfth_moment_le_log` already proved in
`MathlibExt.NumberTheory.ZetaSubconvexityBoundsTwelfthMomentLog`.

The first proof of the twelfth moment bound on the critical line is due to D. R. Heath-Brown,
*The twelfth power moment of the Riemann-function*, Quart. J. Math. Oxford Ser. (2) 29 (1978),
443-462 (not read; unverified). This formalization makes no claim of independence or priority.

## References

* D. R. Heath-Brown, *The twelfth power moment of the Riemann-function*, Quart. J. Math. Oxford
  Ser. (2) 29 (1978), 443-462 (not read; unverified).
* Guodong Hua, *The General Divisor Problem of Cusp Form Coefficients over Arithmetic Progressions*,
  INTEGERS 24 (2024), Article A3, Lemma 2.4, equation (9) (not read; unverified).
* Guodong Hua, *On Higher Moments of Dirichlet Coefficients Attached to Symmetric Power
  L-Functions Over Certain Sequences of Positive Integers*, INTEGERS 24 (2024), Article A28,
  Lemma 5, equation (21) (not read; unverified).
-/

namespace MetaMathlibExt

@[expose] public section

open Complex

/-- On the critical line `1 / 2 + t * I`, `t ↦ ‖riemannZeta (1 / 2 + t * I)‖ ^ 12` is continuous. -/
private theorem continuous_zeta_critical_pow12 :
    Continuous fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖ ^ 12 := by
  have hne : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro t ht
    have hre := congrArg Complex.re ht
    norm_num at hre
  have hcont : Continuous fun t : ℝ => riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h1 : ContinuousAt riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) :=
      (differentiableAt_riemannZeta (hne t)).continuousAt
    have h2 : ContinuousAt (fun s : ℝ => (1 / 2 : ℂ) + (s : ℂ) * I) t :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    exact ContinuousAt.comp h1 h2
  exact (continuous_norm.comp hcont).pow 12

/-- **Twelfth moment of the Riemann zeta function on the critical line.** For every
$\varepsilon > 0$ there is a constant $C$ such that for every real $T \ge 1$,
$$\int_1^T |\zeta(1/2 + it)|^{12} \, dt \le C T^{2+\varepsilon}.$$
This is Heath-Brown's bound in the form quoted by the sources.

Source: Guodong Hua, *The General Divisor Problem of Cusp Form Coefficients over Arithmetic
Progressions*, INTEGERS 24 (2024), Article A3, Lemma 2.4, equation (9); Guodong Hua, *On
Higher Moments of Dirichlet Coefficients Attached to Symmetric Power L-Functions Over
Certain Sequences of Positive Integers*, INTEGERS 24 (2024), Article A28, Lemma 5,
equation (21). -/
public theorem riemannZeta_twelfth_moment_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (1 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 12 ≤ C * T ^ (2 + ε) := by
  obtain ⟨C₀, T₀, hlog⟩ := riemannZeta_twelfth_moment_le_log
  have hlim := (isLittleO_log_rpow_rpow_atTop (17 : ℝ) hε).bound (show (0 : ℝ) < 1 by norm_num)
  rw [Filter.eventually_atTop] at hlim
  obtain ⟨T₁, hT₁⟩ := hlim
  set U : ℝ := max (max T₀ T₁) 2 with hU_def
  have hU2 : 2 ≤ U := le_max_right _ _
  have hU1 : 1 ≤ U := by linarith
  have hUT₀ : T₀ ≤ U := (le_max_left _ _).trans (le_max_left _ _)
  have hUT₁ : T₁ ≤ U := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := U)).exists_bound_of_continuousOn
    continuous_zeta_critical_pow12.continuousOn
  set B : ℝ := max M 0 with hB_def
  have hB0 : 0 ≤ B := le_max_right _ _
  refine ⟨max (max C₀ 0) (B * (U - 1)), fun T hT => ?_⟩
  have hTpos : 0 < T := by linarith
  by_cases hTU : U ≤ T
  · have h1 := hlog T (hUT₀.trans hTU)
    have h2 := hT₁ T (hUT₁.trans hTU)
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT
    have hpow_nn : 0 ≤ T ^ ε := Real.rpow_nonneg hTpos.le ε
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn 17), Real.norm_of_nonneg hpow_nn,
      one_mul, show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    have hC0 : C₀ ≤ max C₀ 0 := le_max_left _ _
    have hC0' : max C₀ 0 ≤ max (max C₀ 0) (B * (U - 1)) := le_max_left _ _
    have hstep1 : C₀ * T ^ 2 * Real.log T ^ 17 ≤ max C₀ 0 * T ^ 2 * Real.log T ^ 17 := by
      have hnn : 0 ≤ T ^ 2 * Real.log T ^ 17 := by positivity
      nlinarith
    have hstep2 : max C₀ 0 * T ^ 2 * Real.log T ^ 17 ≤ max C₀ 0 * T ^ 2 * T ^ ε := by
      have hnn : 0 ≤ max C₀ 0 * T ^ 2 := by positivity
      nlinarith
    have hrpow : T ^ (2 + ε) = T ^ 2 * T ^ ε := by
      rw [Real.rpow_add hTpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hstep3 : max C₀ 0 * T ^ 2 * T ^ ε ≤ max (max C₀ 0) (B * (U - 1)) * T ^ (2 + ε) := by
      rw [hrpow, mul_assoc]
      exact mul_le_mul_of_nonneg_right hC0' (by positivity)
    exact h1.trans (hstep1.trans (hstep2.trans hstep3))
  · have hTU' : T < U := lt_of_not_ge hTU
    have hint : IntervalIntegrable (fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖ ^ 12)
        MeasureTheory.volume 1 T :=
      continuous_zeta_critical_pow12.intervalIntegrable 1 T
    have hle : ∫ t in (1 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 12 ≤
        ∫ _t in (1 : ℝ)..T, B := by
      refine intervalIntegral.integral_mono_on hT hint intervalIntegrable_const fun t ht => ?_
      have htU : t ∈ Set.Icc (1 : ℝ) U := ⟨ht.1, ht.2.trans hTU'.le⟩
      have hmt := hM t htU
      rw [Real.norm_of_nonneg (by positivity)] at hmt
      exact hmt.trans (le_max_left M 0)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : T - 1 ≤ U - 1 := by linarith
    have hBU : (T - 1) * B ≤ B * (U - 1) := by nlinarith
    have hTpow : 1 ≤ T ^ (2 + ε) := Real.one_le_rpow hT (by linarith)
    have hB_le : B * (U - 1) ≤ max (max C₀ 0) (B * (U - 1)) := le_max_right _ _
    have hBU_nn : 0 ≤ B * (U - 1) := mul_nonneg hB0 (by linarith)
    have hfin : B * (U - 1) ≤ max (max C₀ 0) (B * (U - 1)) * T ^ (2 + ε) := by
      calc B * (U - 1) = B * (U - 1) * 1 := (mul_one _).symm
        _ ≤ max (max C₀ 0) (B * (U - 1)) * T ^ (2 + ε) :=
          mul_le_mul hB_le hTpow zero_le_one (hBU_nn.trans hB_le)
    exact hle.trans (hBU.trans hfin)

end

end MetaMathlibExt
