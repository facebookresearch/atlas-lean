/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.RankedTreeChildFringe
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.UniformOn

/-!
# Limit laws for the fringe of a uniform ranked tree-child network

The sample at index `k` is the full finite space of ordered forward histories, with `n = k+1`
leaves. Section 2 of the source identifies its pattern-count law with that of a uniformly
sampled ranked tree-child network. The joint Poisson statement uses one and the same history
for both coordinates and a product measure only for the limit.
-/

@[expose] public section

namespace RankedTreeChild

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

/-- Uniform probability on the complete finite space of `k`-event forward histories.
Each coordinate is an independent, uniformly chosen ordered pair of the slots at its rank.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, §2, forward construction. -/
noncomputable abbrev law (k : ℕ) := uniformOn (Set.univ : Set (History k))

/-- Under uniform forward growth, with `n = k+1` leaves, cherries converge in law to
Poisson(1/4), and the trident count centered at `n/7` and divided by `√(24n/637)` converges
to the standard normal. Every moment of the trident count centered at its *exact mean* and
divided by the same scale tends to the corresponding standard normal moment, including zero
limits for odd orders.
Sources: Bienvenu, Lambert and Steel, arXiv:2007.09701, Theorem 4.2(i) (cherries), recalled in
Fuchs, Liu and Yu, arXiv:2204.07676, (1). The trident normal and moment limits are due to Fuchs,
Liu and Yu, Theorem 1 and Proposition 1, with the convention of Remark 1;
Random Structures & Algorithms 64 (2024), 15–37, https://doi.org/10.1002/rsa.21177. -/
public theorem_wanted heightOne_limitLaws :
    TendstoInDistribution (fun k (h : History k) => fringeCount false h) atTop id law
      (poissonMeasure (1 / 4)) ∧
    TendstoInDistribution (fun k (h : History k) =>
      ((fringeCount true h : ℝ) - (k + 1 : ℝ) / 7) / Real.sqrt (24 * (k + 1 : ℝ) / 637))
      atTop id law (gaussianReal 0 1) ∧
    ∀ m : ℕ, Tendsto (fun k : ℕ => 𝔼 h : History k,
      (((fringeCount true h : ℝ) - tridentMean k) / Real.sqrt (24 * (k + 1 : ℝ) / 637)) ^ m)
      atTop (𝓝 (∫ x : ℝ, x ^ m ∂gaussianReal 0 1))

/-- With all ordered histories of `n = k+1` leaves equally likely, the two Figure 3(a)
counts tend to zero in L¹ (their means tend to zero since counts are nonnegative). The five
Figure 3(b) counts tend in distribution to Poisson laws of rates `1/8, 1/28, 1/56, 1/14,
1/28`, respectively. For the two Figure 3(c) counts, subtract `μn` and divide by `√(vn)`:
the limits are standard normal with `(μ,v)` respectively `(4/77,4575916/137582445)` and
`(2/77,2930764/137582445)`. Finally, the joint limit of (b-i) and cherries consists of
independent Poisson variables with rates `1/8` and `1/4` in that order.
Sources: Fuchs, Liu and Yu, arXiv:2204.07676, Figure 3, Theorem 2 and Proposition 2(b);
Random Structures & Algorithms 64 (2024), 15–37, https://doi.org/10.1002/rsa.21177. -/
public theorem_wanted heightTwo_limitLaws :
    (∀ s : TwoEventShape, s = .aI ∨ s = .aII →
      Tendsto (fun k : ℕ => 𝔼 h : History k, (twoEventCount s h : ℝ)) atTop (𝓝 0)) ∧
    (∀ (s : TwoEventShape) (r : NNReal),
      (s, r) ∈ [(.bI, 1/8), (.bII, 1/28), (.bIII, 1/56), (.bIV, 1/14), (.bV, 1/28)] →
      TendstoInDistribution (fun k (h : History k) => twoEventCount s h) atTop id law
        (poissonMeasure r)) ∧
    (∀ (s : TwoEventShape) (μ v : ℝ),
      (s, μ, v) ∈ [(.cI, 4/77, 4575916/137582445), (.cII, 2/77, 2930764/137582445)] →
      TendstoInDistribution (fun k (h : History k) =>
        ((twoEventCount s h : ℝ) - μ * (k + 1 : ℝ)) / Real.sqrt (v * (k + 1 : ℝ)))
        atTop id law (gaussianReal 0 1)) ∧
    TendstoInDistribution (fun k (h : History k) => (twoEventCount .bI h, fringeCount false h))
      atTop id law ((poissonMeasure (1/8)).prod (poissonMeasure (1/4)))

end RankedTreeChild
