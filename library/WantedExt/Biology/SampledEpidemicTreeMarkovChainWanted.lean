/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SampledEpidemicTree

/-!
# Coalescence and sampling times of an epidemic tree form a killed Markov chain

In the epidemic of `Domains.Biology.Epidemiology.SampledEpidemicTree`, Lambert, Alexander and
Stadler (2013) show that the sampling times and coalescence times `S₁, (R₂, S₂), (R₃, S₃), …` of
the tips sampled by time `t`, read in contour (left-to-right) order, form a killed Markov chain
whose transitions depend only on the last sampling time, with explicit initial law, transitions
and killing probability in terms of the `q`-scale function of the contour of unsampled
infectives (Theorem 6.3), and an explicit likelihood of the sampled tree (Corollary 6.4).

## References

* [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death and
  sampling with applications to epidemics* (Theorem 6.3, (12)–(14) and
  Corollary 6.4)][lambert2013phylogenetic].
-/

@[expose] public section

open MeasureTheory Set Domains.Biology.Epidemiology.SampledEpidemicTree
open Domains.Biology.PopulationGenetics
open scoped ENNReal

namespace WantedExt.Biology.SampledEpidemicTreeMarkovChainWanted

/-- **The coalescence and sampling times of a sampled epidemic tree form a killed Markov chain**
(Lambert, Alexander and Stadler, Theorem 6.3 and Corollary 6.4). Let `W` be the `q`-scale
function of the contour of unsampled infectives, the scale function of `killedLifespanMeasure M`.
There is a killed Markov chain `L` whose transitions depend only on the last sampling time, such
that:

* the sampling and coalescence times `S₁, (R₂, S₂), (R₃, S₃), …` of the tips sampled by time
  `t`, read in contour order, have the law of `L`: for every `n`, the law of the first `n + 1`
  tips is the law of the first `n + 1` states of `L`;
* `S₁` has law `firstLaw M W`: on `0 < z ≤ t`, for both terms,
  `P(S₁ ∈ dz) = c₂ P(V₂ ∈ dz) + (c₂ ∫_{(0, z]} W'(z - u) V₂(du) - C(z) C(t) / (b U(t))) dz`; and
  the probability that at least one infective is sampled by time `t` is
  `p = C(t) / (b U(t))`;
* after a sample at time `x ∈ (0, t]`, the chain is killed with probability
  `k(x) = U(t - x) / U(t)`, and for `y ∈ [0, x)` its next pair `(R, S)` satisfies
  `Pₓ(R > y, S ∈ dz) = (C(z - y) U(t - x) / U(t - y) - 1_{z ≥ x} C(z - x)) dz` on `(y, t)`;
* if `V₂` puts no mass at `∞` and has a density, then `S₁` has density
  `g(z) = b⁻¹ (C'(z) - C(z) C(t) / U(t))` on `(0, t]`; after a sample at `x ∈ (0, t]`, the next
  pair has density
  `f(x; y, z) = U(t - x) / U(t - y) (C'(z - y) - C(z - y) C(t - y) / U(t - y))` on
  `0 ≤ y < min x z`, `z < t`; when `p > 0`, the law of a sampled tree with exactly `n + 1` tips,
  divided by `p`, has density
  `L_S = g(z₁) k(z_{n+1}) / p · ∏ f(z_{i-1}; y_i, z_i)` on the valid paths; and when there are
  exactly `n + 1` tips with positive probability, the law of the sampled tree conditional on
  having exactly `n + 1` tips is the normalized measure with density `L_S`.

The last clause, the law conditional on exactly `n + 1` tips, is derived here from the
likelihood `L_S`. The source's remark after Theorem 6.3, on the chain conditioned on its number of
samples, and its likelihood `L_n` in Corollary 6.4 are not stated here.

Source: [Lambert, Alexander and Stadler, *Phylogenetic analysis accounting for age-dependent death
and sampling with applications to epidemics* (Theorem 6.3, pp. 13–14, (12)–(14), p. 14, and
Corollary 6.4, p. 15)][lambert2013phylogenetic]. -/
public theorem_wanted exists_sampledTreeLaw (M : EpidemicModel) (W : ℝ → ℝ)
    (hW : SplittingTree.IsScaleFunction (killedLifespanMeasure M) W) :
    ∃ L : SampledTreeLaw,
      IsLawOfSampledTree M L ∧
      L.first = firstLaw M W ∧
      L.first univ = ENNReal.ofReal (nonemptyProb M W) ∧
      (∀ x ∈ Ioc 0 M.t, L.step x univ = ENNReal.ofReal (1 - killProb M W x)) ∧
      (∀ x ∈ Ioc 0 M.t, ∀ y ∈ Ico 0 x, ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioo y M.t →
        L.step x (Ioi y ×ˢ A) =
          ∫⁻ z in A, ENNReal.ofReal (transitionTailDensity M W x y z)) ∧
      ∀ v₂ : ℝ → ℝ, Measurable v₂ → (∀ z, 0 ≤ v₂ z) → M.V2 {⊤} = 0 →
        M.V2.map ENNReal.toReal = volume.withDensity (fun z => ENNReal.ofReal (v₂ z)) →
          L.first = firstDensityLaw M W ∧
          (∀ x ∈ Ioc 0 M.t, L.step x = transitionDensityLaw M W x) ∧
          (0 < nonemptyProb M W → ∀ n,
            (ENNReal.ofReal (nonemptyProb M W))⁻¹ • exactSampledTreePathLaw M n =
              sampledTreeDensityLaw M W n) ∧
          ∀ n, exactSampledTreePathLaw M n univ ≠ 0 →
            (exactSampledTreePathLaw M n univ)⁻¹ • exactSampledTreePathLaw M n =
              (sampledTreeDensityLaw M W n univ)⁻¹ • sampledTreeDensityLaw M W n

end WantedExt.Biology.SampledEpidemicTreeMarkovChainWanted
