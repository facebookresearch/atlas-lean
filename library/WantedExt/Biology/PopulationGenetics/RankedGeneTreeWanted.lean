/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.RankedGeneTreeCost
public import Domains.Biology.PopulationGenetics.RankedGeneTreeRankedProbabilityRoot
public import Domains.Biology.PopulationGenetics.RankedGeneTreeBoundaryMassPosIff
public import Domains.Biology.PopulationGenetics.RankedGeneTreeIntervalMassEqSpectral
public import Domains.Biology.PopulationGenetics.RankedGeneTreeTotalRateStrictAnti
public import Domains.Biology.PopulationGenetics.RankedGeneTreeRankingsEquivLabeledHistories

/-!
# Computing ranked tree probabilities in polynomial time

With `r` finite epochs elapsed the present-to-past index is at the species divergence
`s_{n-1-r}` of Stadler and Degnan. Thus the source's `g_i` is `minimumLineages S G r`.
In the next finite epoch `q = n - ℓ` prescribed events have already occurred. Our stretch
`q+j` is the source's `k_{i,m-j,z}` (the opposite numbering of the same stretches).
Above the root use uniform random joining, not a finite interval of infinite real length.

Source: T. Stadler and J. H. Degnan, “A polynomial time algorithm for calculating the
probability of a ranked gene tree given a species tree”, Algorithms for Molecular Biology
7, 7 (2012), Theorems 1–3 (Eqs. 1–4), Corollaries 4–5, Eqs. 8–10, “An algorithm”,
Remark 6 and “Computing probabilities of unranked gene tree topologies” (not read; unverified).
<https://doi.org/10.1186/1748-7188-7-7>
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

open Cslib.Computability
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Finset

variable {n : ℕ}

/-- Corollaries 4–5 and the algorithm: a single program, on raw trees and ages, outputs all
boundary and transition tables and the ranked probability in at most `C n^5` unit steps.
The cost model counts real arithmetic, exponential, indexing, and comparisons; this is not
a bit-complexity estimate and does not assert that naive unfolding of `pathSum` is fast. -/
theorem_wanted ranked_unit_cost : ∃ (code : List RealExpRAM.Instruction) (C : ℕ),
    ∀ (n : ℕ), 2 ≤ n → ∀ (S : DatedTree n) (G : RankedHistory n), ∃ mem,
      RealExpRAM.run code (C * n ^ 5) 0 (Cost.input S G) = some mem ∧ Cost.Outputs S G mem

/-- Remark 6: for completely balanced binary topologies on `2^k` leaves, the number of
rankings eventually exceeds every fixed polynomial bound. Perfect balance is expressed by
every labeled leaf lying under exactly `k` internal clades. This is not a lower bound on
all possible algorithms for unranked probability. -/
theorem_wanted balanced_rankings_superpolynomial (A d : ℕ) : ∃ k₀, ∀ k ≥ k₀,
    ∀ G : RankedHistory (2 ^ k), (∀ a : Fin (2 ^ k),
      ((topology G).filter fun B => a ∈ B ∧ 1 < B.card).card = k) →
    A * (2 ^ k) ^ d < (rankings (2 ^ k) (topology G)).card

end Domains.Biology.PopulationGenetics.RankedGeneTree
