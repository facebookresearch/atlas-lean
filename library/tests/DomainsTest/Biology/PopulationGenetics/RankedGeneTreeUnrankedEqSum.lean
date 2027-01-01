/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeUnrankedEqSum

/-!
# Forgetting ranks: empty, singleton and two-element fibers

The two orders of the disjoint cherries on four leaves must both be counted, with their
own weights. The two-leaf case has no finite epochs.
-/

namespace DomainsTest.Biology.PopulationGenetics.RankedGeneTreeUnrankedEqSum

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.PopulationGenetics.RankedGeneTree Finset

-- A non-adjacent pair keeps the intervening and trailing positions in order.
example : mergeQ (⟨{0, 2}, by decide⟩ : LineagePair 4)
    ([{0}, {1}, {2}, {3}] : List (Finset (Fin 4))) = [{0, 2}, {1}, {3}] := by decide

private def lastPair : RankedHistory 2 :=
  consH ⟨univ, by decide⟩ (fun i => Fin.elim0 i)

example (S : DatedTree 2) :
    geneTreeProb (S.toSpeciesTree (by decide)) (· = topology lastPair) = 1 := by
  have ranks : rankings 2 (topology lastPair) = {lastPair} := by decide +kernel
  rw [unranked_eq_sum S (by decide), ranks, sum_singleton]
  change rootSuffix 2 0 = 1
  norm_num [rootSuffix]

example {n : ℕ} (S : DatedTree n) (hn : 2 ≤ n) :
    geneTreeProb (S.toSpeciesTree (by omega)) (· = ∅) = 0 := by
  have ranks : rankings n ∅ = ∅ := by
    apply eq_empty_of_forall_notMem
    intro G h
    have root := (topology_isBinaryHierarchy G (by omega)).1
    rw [(mem_filter.mp h).2] at root
    exact notMem_empty _ root
  rw [unranked_eq_sum S hn, ranks, sum_empty]

private def abFirst : RankedHistory 4 :=
  consH ⟨{0, 1}, by decide⟩ (consH ⟨{1, 2}, by decide⟩ lastPair)

private def cdFirst : RankedHistory 4 :=
  consH ⟨{2, 3}, by decide⟩ (consH ⟨{0, 1}, by decide⟩ lastPair)

example (S : DatedTree 4) :
    geneTreeProb (S.toSpeciesTree (by decide)) (· = balancedTree 0 1 2 3) =
      rankedProbability S abFirst + rankedProbability S cdFirst := by
  have ranks : rankings 4 (balancedTree 0 1 2 3) = {abFirst, cdFirst} := by decide +kernel
  rw [unranked_eq_sum S (by decide), ranks, sum_pair (by decide +kernel : abFirst ≠ cdFirst)]

end DomainsTest.Biology.PopulationGenetics.RankedGeneTreeUnrankedEqSum
