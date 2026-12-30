/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.BiparentalMoran

/-!
# Genome share of initially advantaged ancestors in the biparental Moran model

Uniform fluid limit, eventual fixation probability and genome mass at a first passage.
-/

open Set Filter
open scoped Topology

namespace Domains.Biology.PopulationGenetics.BiparentalMoran

/-- **Genome share of initially advantaged ancestors.** Coron and Le Jan state the following
limits for fixed `s > 0` and `0 < a < 1`. In a population of `N` haploid hermaphrodites,
start with any `⌊aN⌋` carriers. At each step two uniform parents are drawn with replacement;
the offspring replaces a site sampled with weight `1` on carriers and `1+s` elsewhere.
It inherits the mother's selected allele. At an unlinked locus each parental origin is
equiprobable. Given the pedigree, `U` and `V` sum the probabilities of descent from an initial
carrier over current carriers and noncarriers, respectively; `Y` counts current carriers.

The explicit `trajectory` of (2.12), using the inverse of `x^(1+s)/(1-x)` from `[0,∞)`
to `[0,1)`, uniquely solves (2.11) on `t ≥ 0` from `(a,a,0)` (`explicitSolution`). As `N → ∞`,
`(Y,U,V)/N` at step `⌊Nt⌋` converges in probability to that trajectory uniformly in the max
norm on every `[0,c]` with `c > 0`. The probability of ever reaching `Y = N` tends to one.
For `a < b < 1`, `U/N` at the first hit of `⌊bN⌋` converges in probability to the carrier
coordinate of (2.12) evaluated at frequency `b`. A missing hit means infinite hitting time:
for every `ε > 0` the probability of a missing hit or absolute error greater than `ε` tends
to zero. There is no genome-mass claim at fixation.

Source: [C. Coron and Y. Le Jan, *Genetic contribution of advantaged ancestors in the
biparental Moran model–finite selection* (arXiv:2502.01178v3, Theorem 1.1, Corollary 1.2,
Propositions 2.2, 2.4, 2.7 and (2.11)–(2.12))][coronLeJan2026] (not read; unverified). -/
public theorem_wanted genomeShare {s a : ℝ} (hs : 0 < s) (ha : a ∈ Ioo (0 : ℝ) 1) :
    LimitDynamics s a ∧
    ∀ A : (N : ℕ+) → Finset (Fin N), (∀ N, (A N).card = ⌊a * (N : ℝ)⌋₊) →
      (∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun N : ℕ+ => law N hs {ω | ∃ t ∈ Icc 0 c,
          ε < ‖shares (A N) (population (A N) ω ⌊(N : ℝ) * t⌋₊) - trajectory s a t‖})
          atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ+ => law N hs {ω | ∃ n, (population (A N) ω n).carriers.card = N})
        atTop (𝓝 1) ∧
      ∀ b ∈ Ioo a 1, ∀ ε : ℝ, 0 < ε →
        Tendsto (fun N : ℕ+ => law N hs {ω |
          ¬ HitWithin (A N) ω ⌊b * (N : ℝ)⌋₊ (carrierShare s a b) ε}) atTop (𝓝 0)

end Domains.Biology.PopulationGenetics.BiparentalMoran
