/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.MultistageNeutralOccupancy

/-!
# Limit of a supercritical linear birth–death clone

The clone of the first growing type in the multistage model of Zhang and Bozic is a linear
birth–death process with division rate `b` and death rate `d < b` per cell, started from one cell
(`Domains.Biology.CancerGenomics.MultistageNeutralOccupancy.cloneSize`). Its size normalized by
`e^{(b - d) s}` converges almost surely, and when `d = 0` (a Yule process) the limit `V` is
exponential of rate `1`, `E[e^{-θ V}] = 1 / (1 + θ)`. Together with the proved theorems
`ae_tendsto_firstGrowingCount` and `IsNeutralPhase.integral_exp_neg_mul_limit` of
`Domains.Biology.CancerGenomics.MultistageNeutralOccupancy`, this gives Lemma 1 of the source for
that clone.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.MultistageNeutralOccupancyWanted

open MeasureTheory ProbabilityTheory Filter Topology Real
open Domains.Biology.CancerGenomics.MultistageNeutralOccupancy

open scoped NNReal

/-- **Almost sure limit of a supercritical linear birth–death clone.** For division rate `b` and
death rate `d` per cell with `0 ≤ d < b`, the size `Z(s) = cloneSize b d ω s` at age `s` of a
clone founded by one cell satisfies, for almost every driving sequence `ω` of law
`cloneInputMeasure b d`,

$$\lim_{s \to \infty} e^{-(b - d) s} Z(s) = V(\omega)$$

for a random variable `V`, and if `d = 0` then `V` is exponential of rate `1`, that is
`E[e^{-θ V}] = 1 / (1 + θ)` for `θ ≥ 0`.

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.1
and A.1.1 (the limit `V_{k+1}` of the clone founded by one type-`(k + 1)` cell) and Equation (A2)
(its Laplace transform `1 / (1 + θ)` without death, Appendix A, Assumption 4). -/
public theorem_wanted ae_tendsto_cloneSize (b d : ℝ≥0) (hdb : d < b) :
    ∃ V : (ℕ → (ℕ → ℕ) × ℝ) → ℝ,
      (∀ᵐ ω ∂cloneInputMeasure b d,
        Tendsto (fun s : ℝ ↦ exp (-(((b : ℝ) - d) * s)) * (cloneSize b d ω s : ℝ)) atTop
          (𝓝 (V ω))) ∧
      (d = 0 → HasLaw V (expMeasure 1) (cloneInputMeasure b d))

end WantedExt.Biology.CancerGenomics.MultistageNeutralOccupancyWanted
