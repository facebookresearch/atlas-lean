/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.SplittingTree
public import Mathlib.Probability.ConditionalProbability

/-!
# Expected allelic frequency spectrum of a splitting tree at a fixed time

In a splitting tree with lifetime law `PV` on `(0, ∞]`, birth rate `b` and neutral mutations at
rate `ν` along each lifetime under the infinitely-many-alleles model
(`Domains.Biology.PopulationGenetics.SplittingTree`), Champagnat and Lambert (2012) compute, at
every fixed time `t`, the expected number `A_θ(k, t)` of derived alleles carried by exactly `k`
individuals and the law of the number `Z_0(t)` of carriers of the ancestral allele, given survival
up to time `t`, in terms of the scale function `W` and the clonal scale function `W_ν`
(Corollary 4.3), the mean of `Z_0(t)` given the population size (Corollary 4.4), and the growth of
`E A_θ(k, t)` in the supercritical case (Proposition 5.1).

Source: N. Champagnat and A. Lambert, *Splitting trees with neutral Poissonian mutations I: Small
families*, Stochastic Process. Appl. 122 (2012), 1003–1033, doi:10.1016/j.spa.2011.11.002;
numbering of arXiv:1009.0680: Section 2, Theorem 3.1, Theorem 3.4, Proposition 4.1,
Corollaries 4.3 and 4.4, Proposition 5.1 and Remark 5.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace WantedExt.Biology.PopulationGenetics.SplittingTreeAlleleSpectrumWanted

open Domains.Biology.PopulationGenetics.SplittingTree

/-- **Expected allelic frequency spectrum of a splitting tree at a fixed time** (Champagnat and
Lambert 2012, Corollaries 4.3 and 4.4 and Proposition 5.1). Consider the splitting tree with
neutral Poissonian mutations `measure PV hb hν`: one ancestor born at time `0`, i.i.d. lifetimes
with law `PV` on `(0, ∞]` (`PV {0} = 0`), births of single children at rate `b > 0` during each
life, and mutations at rate `ν > 0` along each life, each creating a new allele (the source writes
`θ` for `ν`); individuals are haploid: each carries one allele and passes it on to each child it
bears. Let `Λ = b PV`, let `ψ` be its Laplace exponent (`laplaceExponent`), let `W` be the
scale function of `Λ` (`IsScaleFunction`: continuous on `[0, ∞)`, with Laplace transform `1 / ψ`
beyond the largest root of `ψ`, `HasLaplace`), and let `W_ν = clonalScale W ν`,
`W_ν(x) = e^{-ν x} W(x) + ν ∫_0^x W(y) e^{-ν y} dy`. At time `t`, let `N_t = popSize ω t` be the
number of individuals alive, `Z_0(t) = ancestralCount ω t` the number of them that carry the
ancestral allele, and `A_θ(k, t) = derivedAlleleCount ω t k` the number of derived alleles carried
by exactly `k` of them; `P⋆` and `E⋆` are the law conditioned on survival up to time `t`, the
event `N_t ≠ 0` (`ProbabilityTheory.cond`). Then:

1. for every `t ≥ 0` and `k ≥ 1`,
   `E⋆ A_θ(k, t) = W(t) ∫_0^t ν e^{-ν x} W_ν(x)⁻² (1 - 1 / W_ν(x)) ^ (k - 1) dx`;
2. for every `t ≥ 0` and `k ≥ 1`,
   `P⋆(Z_0(t) = k) = W(t) e^{-ν t} W_ν(t)⁻² (1 - 1 / W_ν(t)) ^ (k - 1)`;
3. for every `t > 0` and every integer `n ≥ 1`, `E(Z_0(t) | N_t = n) = n e^{-ν t}`;
4. in the supercritical case, when the largest nonnegative root `α` of `ψ` is positive (it is the
   Malthusian parameter), for every `k ≥ 1`,
   `e^{-α t} E A_θ(k, t) → α U_k / (b ψ'(α))` as `t → ∞`, where
   `U_k = ∫_0^∞ ν e^{-ν x} W_ν(x)⁻² (1 - 1 / W_ν(x)) ^ (k - 1) dx` and the expectation is under
   the law of the tree, not conditioned on survival.

The source states part 3 for positive times and positive integers, where the event `N_t = n` has
positive probability; at `t = 0` only the ancestor is alive. An individual that dies exactly at
time `t` counts as alive at `t` (`IsAlive`), which matters only when the ancestor's lifetime
equals `t`, an event of positive probability only when `PV` has an atom at `t`. -/
theorem_wanted expected_alleleSpectrum (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV]
    (hPV : PV {0} = 0) {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν) {W : ℝ → ℝ}
    (hW : IsScaleFunction (ENNReal.ofReal b • PV) W) :
    (∀ t, 0 ≤ t → ∀ k, 1 ≤ k →
      ∫ ω, (derivedAlleleCount ω t k : ℝ) ∂(measure PV hb hν)[|{ω | popSize ω t ≠ 0}] =
        W t * ∫ x in 0..t, ν * Real.exp (-(ν * x)) / clonalScale W ν x ^ 2 *
          (1 - 1 / clonalScale W ν x) ^ (k - 1)) ∧
    (∀ t, 0 ≤ t → ∀ k, 1 ≤ k →
      ((measure PV hb hν)[|{ω | popSize ω t ≠ 0}]).real {ω | ancestralCount ω t = k} =
        W t * Real.exp (-(ν * t)) / clonalScale W ν t ^ 2 *
          (1 - 1 / clonalScale W ν t) ^ (k - 1)) ∧
    (∀ t, 0 < t → ∀ n, 1 ≤ n →
      ∫ ω, (ancestralCount ω t : ℝ) ∂(measure PV hb hν)[|{ω | popSize ω t = n}] =
        n * Real.exp (-(ν * t))) ∧
    (∀ α, 0 < α → IsGreatest {x | 0 ≤ x ∧ laplaceExponent (ENNReal.ofReal b • PV) x = 0} α →
      ∀ k, 1 ≤ k →
        Tendsto (fun t => Real.exp (-(α * t)) *
            ∫ ω, (derivedAlleleCount ω t k : ℝ) ∂(measure PV hb hν)) atTop
          (𝓝 (α * (∫ x in Ioi 0, ν * Real.exp (-(ν * x)) / clonalScale W ν x ^ 2 *
              (1 - 1 / clonalScale W ν x) ^ (k - 1)) /
            (b * deriv (laplaceExponent (ENNReal.ofReal b • PV)) α))))

end WantedExt.Biology.PopulationGenetics.SplittingTreeAlleleSpectrumWanted
