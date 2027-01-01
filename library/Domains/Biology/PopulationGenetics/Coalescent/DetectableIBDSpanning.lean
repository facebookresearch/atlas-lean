/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDSpanning.Variance
import MathlibExt.Probability.BinaryConditionalSign
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# The conditional normal limit for spanning IBD counts

Assume `Regime n N w`: the row parameters `N` and `w` are positive, `n` and `Nw` tend to
infinity, and `Nw/n²` and `n/(Nw)` tend to zero. If `ConditionalSign` holds for the spanning
indicators `hit .spanning (N k) (w k)` under `law (n k)` in every sufficiently late row `k`,
the centered pair count divided by the square root of the sum of its marginal variances
converges in distribution to the standard normal.

## References

* [S. D. Temple and E. A. Thompson, *Identity-by-descent segments in large samples*
(Theorem 3.3)][templeThompson2025ibd].
-/

public section

open MeasureTheory ProbabilityTheory Filter
open ProbabilityTheory.FiniteFamily
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD.Spanning

namespace WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD

private theorem gaussian_of_scaled (φ : ℕ → ℂ) (t : ℝ)
    (h : Tendsto (fun k => (Real.exp (t ^ 2 / 2) : ℂ) * φ k) atTop (nhds 1)) :
    Tendsto φ atTop (nhds (charFun ((gaussianReal 0 1).map id) t)) := by
  let g := Real.exp (t ^ 2 / 2)
  have hg : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have htarget : charFun ((gaussianReal 0 1).map id) t = (g : ℂ)⁻¹ := by
    simp [g, charFun_gaussianReal, ← Complex.exp_neg, Complex.ofReal_exp]
  rw [htarget]
  change Tendsto (fun k => (g : ℂ) * φ k) atTop (nhds 1) at h
  simpa only [← mul_assoc, inv_mul_cancel₀ hg, one_mul, mul_one] using h.const_mul (g : ℂ)⁻¹

private theorem one_row (n : ℕ) {N w t : ℝ} (hN : 0 < N) (hw : 0 < w) (hx : 3 ≤ N * w)
    (hs : ConditionalSign (law n) (hit .spanning N w)) :
    let X := hit (n := n) .spanning N w
    let σ := Real.sqrt (sumVariance (law n) X)
    2 * |t| < σ → ‖(Real.exp (t ^ 2 / 2) : ℂ) * charFun
      ((law n).map (normalizedCenteredSum (law n) X)) t - 1‖ ≤
      Real.exp (t ^ 2 / 2) * (4 * t ^ 2 / σ + 2 * |t| * relativeError n (N * w)) * |t| := by
  intro X σ hk
  obtain ⟨hp, hp1, hv, _, hC⟩ := spanning_variance_bounds n hN hw hx
  have hpos : 0 < σ := by linarith [abs_nonneg t]
  have hsq : σ ^ 2 = sumVariance (law n) X :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => variance_nonneg ..)
  have hε0 : 0 ≤ relativeError n (N * w) := by dsimp [relativeError]; positivity
  have hc : (Fintype.card (LineagePair n) : ℝ) * spanMean (N * w) * (1 - spanMean (N * w))
    = σ ^ 2 := by
    rw [card_lineagePair, hsq]; exact hv.symm
  rw [← hsq] at hC
  exact binary_char_bound (law n) X hpos hp hp1 hε0
    (fun i => measurable_hit ..) (fun i u => by dsimp [X, hit]; split <;> simp)
    (fun i => integral_hit_spanning i hN hw) hc hs hC t (by linarith)

/-- Theorem 3.3, for the **spanning** event. The centered pair count divided by the square root
of the sum of its marginal variances tends weakly to the standard normal, conditional on the
stated sign assumption for these spanning indicators. `N` counts haploid gene copies (twice the
diploid individual count), time is in units of `N` generations, and `w` is in Morgans. -/
theorem tendsto_standardized_spanning (n : ℕ → ℕ) (N w : ℕ → ℝ)
    (hscale : Regime n N w)
    (hsign : ∀ᶠ k in atTop, ConditionalSign (law (n k)) (hit .spanning (N k) (w k))) :
    TendstoInDistribution (fun k => normalizedCenteredSum (law (n k)) (hit .spanning (N k) (w k)))
      atTop id (fun k => law (n k)) (gaussianReal 0 1) := by
  let X k := hit (n := n k) .spanning (N k) (w k)
  let W k := normalizedCenteredSum (law (n k)) (X k)
  let σ k := Real.sqrt (sumVariance (law (n k)) (X k))
  let L k := N k * w k
  let ε k := relativeError (n k) (L k)
  have hσ : Tendsto σ atTop atTop := Real.tendsto_sqrt_atTop.comp (sumVariance_tendsto hscale)
  have hε : Tendsto ε atTop (nhds 0) := by
    simpa [ε, relativeError, L] using (hscale.sparse_sample.const_mul 288).add
      ((hscale.sparse_sample.pow 2).const_mul 1728)
  have hm (k) : Measurable (W k) := by
    apply Measurable.div_const
    exact Finset.measurable_sum _ fun i _ => (measurable_hit ..).sub measurable_const
  apply (tendstoInDistribution_iff_tendsto_charFun (fun k => (hm k).aemeasurable)
    aemeasurable_id).mpr
  intro t
  let φ k := charFun ((law (n k)).map (W k)) t
  let g := Real.exp (t ^ 2 / 2)
  have hbd : ∀ᶠ k in atTop, ‖(g : ℂ) * φ k - 1‖ ≤ g * (4 * t ^ 2 / σ k + 2 * |t| * ε k) * |t| := by
    filter_upwards [hsign, hscale.scaled_increases.eventually_ge_atTop 3,
      hσ.eventually_gt_atTop (2 * |t|)] with k hs hx hk
    exact one_row (n k) (hscale.population_pos k) (hscale.threshold_pos k) hx hs hk
  have ht0 : Tendsto (fun k => g * (4 * t ^ 2 / σ k + 2 * |t| * ε k) * |t|) atTop (nhds 0) := by
    simpa using (((tendsto_const_nhds.div_atTop hσ).add
      (hε.const_mul (2 * |t|))).const_mul g).mul_const |t|
  have hφ : Tendsto (fun k => (g : ℂ) * φ k) atTop (nhds 1) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd ht0)
  exact gaussian_of_scaled φ t hφ

end WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD
