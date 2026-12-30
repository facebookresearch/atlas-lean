/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDSpanning

/-!
# Checks for the scalar spanning limit and its normalization

The finite-row checks use the marked-tree law. The limit check assumes `Regime n N w` and,
for all sufficiently large `k`, `ConditionalSign (law (n k)) (hit .spanning (N k) (w k))`.
-/

public section

open MeasureTheory ProbabilityTheory Filter ProbabilityTheory.FiniteFamily
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD.Spanning

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.DetectableIBDSpanning

/-- Two gene copies per diploid individual: at `Nw = 2` the spanning and one-sided
probabilities differ on the same four-leaf tree. -/
theorem four_leaf_marginals (s : LineagePair 4) : (∫ u, hit .spanning 2 1 s u ∂law 4) = 9 / 25 ∧
    (∫ u, hit .right 2 1 s u ∂law 4) = 1 / 5 := by
  rw [integral_hit_spanning s (by norm_num) one_pos, integral_hit_right s (by norm_num) one_pos]
  norm_num [spanMean]

/-- Three pairs, each with mean `5/9`. The squared normalizer sums their marginal variances. -/
theorem three_leaf_normalizer : sumVariance (law 3) (hit .spanning 1 1) = 20 / 27 := by
  rw [omega_hits (p := spanMean (1 * 1)) .spanning 1 1
    (fun s => integral_hit_spanning s one_pos one_pos)]
  norm_num [spanMean, Nat.choose_two_right]

-- The conditional sign is needed only eventually; the probability spaces vary with k.
example (n : ℕ → ℕ) (N w : ℕ → ℝ) (hr : Regime n N w)
    (hs : ∀ᶠ k in atTop, ConditionalSign (law (n k)) (hit .spanning (N k) (w k))) :
    TendstoInDistribution (fun k => normalizedCenteredSum (law (n k)) (hit .spanning (N k) (w k)))
      atTop id (fun k => law (n k)) (gaussianReal 0 1) :=
  WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD.tendsto_standardized_spanning
    n N w hr hs

end DomainsTest.Biology.PopulationGenetics.Coalescent.DetectableIBDSpanning
