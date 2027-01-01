/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.Statistics.FracMinHash

/-!
# Limit law for the fraction of marked labels in a Bernoulli subset

The finite containment ratio is `ProbabilityTheory.FracMinHash.ratio`. This module states its
Gaussian limit along populations in which the marked and unmarked counts grow and their
relative proportions stabilize. It uses weak convergence of laws because the finite sample
space depends on the population size. No sequence or hash implementation is assumed.
-/

@[expose] public section

namespace ProbabilityTheory.FracMinHash

open Filter MeasureTheory Topology
open scoped unitInterval ProbabilityTheory

/-- The `n` marked labels in a population of `n + m` labels, using its initial segment. -/
def markedLabels (n m : ℕ) : Finset (Fin (n + m)) :=
  Finset.univ.map (Fin.castLEEmb (Nat.le_add_right n m))

/-- **Centered and scaled containment law.** Retain each of the `n + m` labels independently
with probability `p`. Take the proportion of marked labels among those retained (zero when
none are retained), subtract `n / (n + m)`, and multiply by `√(n + m)`. -/
noncomputable def scaledContainmentLaw (p : unitInterval) (n m : ℕ) : ProbabilityMeasure ℝ :=
  (setBer((Set.univ : Set (Fin (n + m))), p)).toProbabilityMeasure.map
    (fun S => Real.sqrt (n + m : ℝ) * (ratio (markedLabels n m) S - (n : ℝ) / (n + m)))

/-- **Containment ratio central limit law.** Fix retention probability `0 < p < 1`. Let `n` and
`m` be sequences of marked and unmarked counts tending to infinity with the marked fraction
`n / (n + m)` tending to `c ∈ (0, 1)`. The centered ratio, scaled by `√(n + m)`, converges in
distribution to the mean-zero Gaussian with variance `c (1 - c) (1 - p) / p`. The ratio is zero
on an empty retained subset, and the centering uses the current marked fraction, not `c`.

This uses the rescaled variance from Theorem 3: multiplying its first-order variance by
`n + m` gives `(n / (n + m)) (m / (n + m)) (1 - p) / p`. The right side printed in Theorem 4
instead gives the unscaled first-order variance, not the variance of the limiting law.

Source: M. Rahman Hera, N. T. Pierce-Ward and D. Koslicki, *Genome Research* 33 (2023),
1061–1068, Theorems 3–4, doi:10.1101/gr.277651.123. -/
public theorem_wanted tendsto_scaledContainmentLaw (p : unitInterval) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (n m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop) (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1)
    (hfraction : Tendsto (fun k => (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 c)) :
    let variance := Real.toNNReal (c * (1 - c) * (1 - (p : ℝ)) / (p : ℝ))
    Tendsto (fun k => scaledContainmentLaw p (n k) (m k)) atTop
      (𝓝 (gaussianReal 0 variance).toProbabilityMeasure)

end ProbabilityTheory.FracMinHash
