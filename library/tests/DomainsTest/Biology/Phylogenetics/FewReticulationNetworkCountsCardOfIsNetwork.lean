/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCountsCardOfIsNetwork
import Mathlib.Tactic.FinCases

/-!
# Tests for the vertex count of a binary phylogenetic network

A seven-vertex network has a root, tree vertices, leaves and a reticulation. The examples
establish its network hypotheses and apply
`WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.card_of_isNetwork`.

## Main results

* `DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsCardOfIsNetwork.odd_card`:
  a finite binary phylogenetic network has an odd number of vertices.

## References

* Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
  networks with few reticulation vertices: exact enumeration and corrections", Australasian
  Journal of Combinatorics 81 (2021), 257–282, <https://ajc.maths.uq.edu.au/v81.p257>;
  arXiv:2006.15784, <https://doi.org/10.48550/arXiv.2006.15784>, Section 1.
-/

namespace DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsCardOfIsNetwork

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Digraph.SecondNeighborhood (outDegree outNeighborhood)
open WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted (card_of_isNetwork)

private def network : Digraph (Fin 7) where
  Adj u v := (u, v) ∈ ({(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6)} :
    Finset (Fin 7 × Fin 7))

private instance : DecidableRel network.Adj := by
  unfold network
  infer_instance

private theorem network_isNetwork : IsNetwork network 0 := by
  have horder : network.IsTopologicalOrder (Equiv.refl (Fin 7)) := by
    unfold Digraph.IsTopologicalOrder
    decide
  refine ⟨horder.isAcyclic, ?_, ?_⟩
  · intro v
    have h01 : Relation.ReflTransGen network.Adj 0 1 := .single (by decide)
    have h02 : Relation.ReflTransGen network.Adj 0 2 := .single (by decide)
    have h03 : Relation.ReflTransGen network.Adj 0 3 := h01.tail (by decide)
    fin_cases v
    · exact .refl
    · exact h01
    · exact h02
    · exact h03
    · exact h01.tail (by decide)
    · exact h02.tail (by decide)
    · exact h03.tail (by decide)
  · simp only [inDegree, outDegree, ← Set.fintypeCard_eq_ncard,
      Nat.card_eq_fintype_card, Fintype.card_subtype, outNeighborhood, Set.mem_ofPred_eq]
    decide

example : leafCount network = 3 ∧ reticulationCount network = 1 := by
  simp only [leafCount, reticulationCount, IsReticulation, inDegree, outDegree,
    ← Set.fintypeCard_eq_ncard, Nat.card_eq_fintype_card, Fintype.card_subtype,
    outNeighborhood, Set.mem_ofPred_eq]
  decide

example : Fintype.card (Fin 7) + 1 = 2 * leafCount network + 2 * reticulationCount network :=
  card_of_isNetwork network_isNetwork

/-- `DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsCardOfIsNetwork.odd_card`
derives odd vertex cardinality for a finite binary phylogenetic network. -/
public theorem odd_card {V : Type*} [Fintype V] {G : Digraph V} {r : V}
    (h : IsNetwork G r) : Odd (Fintype.card V) := by
  have hc := card_of_isNetwork h
  refine ⟨leafCount G + reticulationCount G - 1, ?_⟩
  omega

end DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsCardOfIsNetwork
