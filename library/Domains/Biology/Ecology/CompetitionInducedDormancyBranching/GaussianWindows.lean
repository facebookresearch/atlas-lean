/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Continuous moments on translated Gaussian windows

For a continuous real observable `f`, its integral on `[-2 - x, 2 - x]` is continuously
differentiable in `x`. For the centered Gaussian of variance `ρ²`, this integral of the density
is strictly positive at every `x` when `ρ > 0`.
-/

@[expose] public section

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.GaussianMoments
open MeasureTheory ProbabilityTheory Set

/-- The real interval integral of `f` from `-2 - x` to `2 - x`. -/
noncomputable def window (f : ℝ → ℝ) (x : ℝ) := ∫ t in (-2 - x)..(2 - x), f t

/-- If `f : ℝ → ℝ` is continuous, its translated interval integral `window f` is `C¹`. -/
lemma smooth_window {f : ℝ → ℝ} (hf : Continuous f) : ContDiff ℝ 1 (window f) := by
  let F (u : ℝ) := ∫ t in (0 : ℝ)..u, f t
  have hd (u : ℝ) : HasDerivAt F (f u) u := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr ⟨fun u => (hd u).differentiableAt,
    (show deriv F = f from funext (fun u => (hd u).deriv)) ▸ hf⟩
  have hw : window f = fun x => F (2 - x) - F (-2 - x) := funext fun x =>
    (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 (2 - x))
      (hf.intervalIntegrable 0 (-2 - x))).symm
  rw [hw]
  exact (hF.comp (contDiff_const.sub contDiff_id)).sub (hF.comp (contDiff_const.sub contDiff_id))

/-- Lebesgue integration over the closed interval `[-2 - x, 2 - x]` gives `window f x`. -/
lemma set_as_window (f : ℝ → ℝ) (x : ℝ) : ∫ t in Icc (-2 - x) (2 - x), f t = window f x := by
  rw [integral_Icc_eq_integral_Ioc, window, intervalIntegral.integral_of_le (by linarith)]

/-- For `ρ ≥ 0`, `gaussianPDFReal 0 (ρ²)` is continuous as a function of the real argument. -/
lemma pdf_cont (ρ : NNReal) : Continuous (gaussianPDFReal 0 (ρ ^ 2)) := by
  unfold gaussianPDFReal
  fun_prop

/-- For `ρ > 0`, the centered Gaussian density of variance `ρ²` has strictly positive integral
on `[-2 - x, 2 - x]` for every real `x`. -/
lemma zpos {ρ : NNReal} (hρ : 0 < ρ) (x : ℝ) : 0 < window (gaussianPDFReal 0 (ρ ^ 2)) x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on ((pdf_cont ρ).intervalIntegrable _ _)
    (fun t _ => gaussianPDFReal_pos _ _ _ (pow_ne_zero 2 hρ.ne')) (by linarith)

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted.GaussianMoments
