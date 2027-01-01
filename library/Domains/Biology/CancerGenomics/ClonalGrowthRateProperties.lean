/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ClonalGrowthRate
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Properties of the clonal growth fit to serial cancer cell fractions

`clonalGrowthFromSerialCCF` collects what the fit of
`Domains.Biology.CancerGenomics.ClonalGrowthRate` gives for positive clone sizes at two or more
increasing visits: the two-visit secant and the least-squares slope, the residual standard error,
the back-extrapolated size, the recovery of an exact exponential path, and the times to double or
to halve.

`fitPair` is the fit as a map on fraction series. It is measurable, so any probability measure on
fraction series, and not only a discrete one, has a law of fitted rate and initial size,
`posteriorEstimates`.
-/

@[expose] public section

namespace WantedExt.Biology.ClonalGrowthRateWanted

open MeasureTheory
open Domains.Biology.CancerGenomics.ClonalGrowthRate
  (backExtrapolatedSize backExtrapolatedSize_expGrowthPath cloneSize cloneSize_pos
    expGrowthPath_double expGrowthPath_halve factorTwoTime logLinearRate
    logLinearRate_expGrowthPath logLinearRate_pair logRateStdError log_expGrowthPath twoPointRate)
open MathlibExt.Analysis.ODE.ExponentialGrowth (expGrowthPath)
open MathlibExt.Biology.CancerGenomics.CancerCellFraction (ccfMLE)
open MathlibExt.Probability.FiniteProbability
  (olsIntercept olsSlope rssLine rssLine_ols_le sub_sampleMean_eq_zero_of_sxy_self_eq_zero sxy
    sxy_eq_sum_sub_mul sxy_self_eq)

/-- Apply the same rate and earliest-visit back-extrapolation to a fraction series. -/
noncomputable def fitPair (k : ℕ) (t A : Fin (k + 2) → ℝ) (V : ℝ)
    (c : Fin (k + 2) → ℝ) : ℝ × ℝ :=
  let n := fun i => cloneSize (c i) (A i) V
  let r := logLinearRate t n
  (r, backExtrapolatedSize (n 0) r (t 0))

/-- Joint uncertainty law obtained by fitting each series drawn from a supplied CCF posterior. -/
noncomputable def posteriorEstimates (k : ℕ) (t A : Fin (k + 2) → ℝ) (V : ℝ)
    (posterior : Measure (Fin (k + 2) → ℝ)) : Measure (ℝ × ℝ) :=
  Measure.map (fitPair k t A V) posterior

private theorem timeSpread_pos {k : ℕ} {t : Fin (k + 2) → ℝ} (ht : StrictMono t) :
    0 < sxy t t := by
  have h0 : 0 ≤ sxy t t := by
    rw [sxy_self_eq]
    positivity
  refine lt_of_le_of_ne h0 fun h => (ht Fin.zero_lt_one).ne ?_
  linarith [sub_sampleMean_eq_zero_of_sxy_self_eq_zero h.symm 0,
    sub_sampleMean_eq_zero_of_sxy_self_eq_zero h.symm 1]

private theorem logLinearRate_two {k : ℕ} (hk : k = 0) (t n : Fin (k + 2) → ℝ) :
    logLinearRate t n = twoPointRate (t 0) (t 1) (n 0) (n 1) := by
  subst hk
  exact logLinearRate_pair t n

private theorem measurable_fitPair (k : ℕ) (t A : Fin (k + 2) → ℝ) (V : ℝ) :
    Measurable (fitPair k t A V) := by
  have hrate : Measurable fun c : Fin (k + 2) → ℝ =>
      logLinearRate t fun i => cloneSize (c i) (A i) V := by
    simp only [logLinearRate, olsSlope, cloneSize, sxy_eq_sum_sub_mul]
    fun_prop
  unfold fitPair backExtrapolatedSize
  refine hrate.prodMk (Measurable.mul ?_ (Real.measurable_exp.comp (hrate.mul_const _).neg))
  unfold cloneSize
  fun_prop

set_option linter.unusedVariables false in
/-- **Properties of the clonal growth fit to serial cancer cell fractions.**
Serial clonal-growth estimation from purity- and copy-number-corrected CCFs.
For `m = k + 2` strictly increasing visits after treatment starts at time zero, use
`ccfMLE` for the point fractions and `Nᵢ = cᵢ * Aᵢ * V` for absolute sizes. Positive
fractions, counts and volume are required for log kinetics; zero fractions are excluded.
The log-size OLS slope agrees with the two-visit secant, minimizes squared residuals with
an intercept, and has residual standard error `sqrt (RSS / ((m - 2) * S_tt))` when `m > 2`.
This reports the usual residual estimate without asserting confidence-interval coverage.
Back-extrapolation uses the earliest observation, rather than the fitted OLS intercept.
A constant-rate exponential model has affine log size and is recovered exactly. Nonzero
fitted rates give time `log 2 / |r|` to double or halve the fitted trajectory; zero gives none.
Uncertainty is the pushforward of a supplied joint posterior on fraction series, supported
almost surely on positive fractions at most one. No independence across visits is assumed.

A first visit at or after time zero and the ranges of purity, copy number and read counts are the
source's setting, in which `ccfMLE` is a cancer cell fraction and `B` the size at treatment start;
the formulas hold without them.

Source: J. A. Burger, D. A. Landau, A. Taylor-Weiner et al., "Clonal evolution in patients
with chronic lymphocytic leukaemia developing resistance to BTK inhibition", Nature
Communications 7, 11589 (2016), Methods "ABSOLUTE analysis and clonal evolution mapping"
and "Mathematical analysis of clonal kinetics", https://doi.org/10.1038/ncomms11589. -/
theorem clonalGrowthFromSerialCCF (k : ℕ)
    (t α q A : Fin (k + 2) → ℝ) (depth alt : Fin (k + 2) → ℕ) (V : ℝ)
    (ht : StrictMono t) (ht₀ : 0 ≤ t 0)
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1) (hq : ∀ i, 1 ≤ q i)
    (hdepth : ∀ i, 0 < depth i) (halt : ∀ i, alt i ≤ depth i)
    (hc : ∀ i, 0 < ccfMLE (α i) (q i) (depth i) (alt i))
    (hA : ∀ i, 0 < A i) (hV : 0 < V)
    (posterior : Measure (Fin (k + 2) → ℝ)) [IsProbabilityMeasure posterior]
    (hposterior : ∀ᵐ c ∂posterior, ∀ i, c i ∈ Set.Ioc (0 : ℝ) 1) :
    let c := fun i => ccfMLE (α i) (q i) (depth i) (alt i)
    let N := fun i => cloneSize (c i) (A i) V
    let y := fun i => Real.log (N i)
    let r := logLinearRate t N
    let a := olsIntercept t y
    let B := backExtrapolatedSize (N 0) r (t 0)
    let T := if r = 0 then none else some (factorTwoTime r)
    let trajectory := expGrowthPath B r
    (∀ i, c i ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 < N i) ∧
    0 < sxy t t ∧
    (k = 0 → r = twoPointRate (t 0) (t 1) (N 0) (N 1)) ∧
    (∀ a' r' : ℝ, rssLine t y a r ≤ rssLine t y a' r') ∧
    (k = 0 → logRateStdError t N = none) ∧
    (0 < k → logRateStdError t N =
      some (Real.sqrt (rssLine t y a r /
        ((((k + 2 : ℕ) : ℝ) - 2) * sxy t t)))) ∧
    fitPair k t A V c = (r, B) ∧
    trajectory (t 0) = N 0 ∧
    (∀ N₀ r₀ : ℝ, 0 < N₀ →
      (∀ i, N i = expGrowthPath N₀ r₀ (t i)) →
      (∀ s : ℝ, Real.log (expGrowthPath N₀ r₀ s) = Real.log N₀ + r₀ * s) ∧
      (∀ i, y i = Real.log N₀ + r₀ * t i) ∧ r = r₀ ∧ B = N₀) ∧
    (r = 0 → T = none) ∧
    (r ≠ 0 → T = some (Real.log 2 / |r|) ∧ 0 < Real.log 2 / |r|) ∧
    (0 < r → ∀ s : ℝ, trajectory (s + Real.log 2 / |r|) = 2 * trajectory s) ∧
    (r < 0 → ∀ s : ℝ, trajectory (s + Real.log 2 / |r|) = trajectory s / 2) ∧
    Measurable (fitPair k t A V) ∧
    IsProbabilityMeasure (posteriorEstimates k t A V posterior) ∧
    (∀ S : Set (ℝ × ℝ), MeasurableSet S →
      posteriorEstimates k t A V posterior S = posterior ((fitPair k t A V) ⁻¹' S)) ∧
    (∀ᵐ c' ∂posterior, ∀ i, 0 < cloneSize (c' i) (A i) V) := by
  intro c N y r a B T trajectory
  have hN : ∀ i, 0 < N i := fun i => cloneSize_pos (hc i) (hA i) hV
  have hspread := timeSpread_pos ht
  have hfit := measurable_fitPair k t A V
  refine ⟨fun i => ⟨⟨hc i, min_le_left _ _⟩, hN i⟩, hspread, fun hk => logLinearRate_two hk t N,
    rssLine_ols_le t y, fun hk => ?_, fun hk => ?_, rfl, ?_, fun N₀ r₀ h₀ hpath => ?_,
    fun hr => ite_eq_left hr,
    fun hr => ⟨ite_eq_right hr, div_pos (Real.log_pos one_lt_two) (abs_pos.2 hr)⟩,
    fun hr s => expGrowthPath_double B s hr, fun hr s => expGrowthPath_halve B s hr, hfit, ?_,
    fun S hS => Measure.map_apply hfit hS, ?_⟩
  · exact ite_eq_right fun h => by omega
  · exact ite_eq_left ⟨by omega, hspread, hN⟩
  · simp only [trajectory, B, expGrowthPath, backExtrapolatedSize, mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]
  · have hr : r = r₀ := by
      simp only [r, funext hpath]
      exact logLinearRate_expGrowthPath ⟨0, 1, (ht Fin.zero_lt_one).ne⟩ h₀ r₀
    refine ⟨log_expGrowthPath h₀ r₀, fun i => ?_, hr, ?_⟩
    · simp only [y, hpath i, log_expGrowthPath h₀]
    · simp only [B, hr, hpath 0, backExtrapolatedSize_expGrowthPath]
  · unfold posteriorEstimates
    infer_instance
  · filter_upwards [hposterior] with c' hc' i using cloneSize_pos (hc' i).1 (hA i) hV

end WantedExt.Biology.ClonalGrowthRateWanted
