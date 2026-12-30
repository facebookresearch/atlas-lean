/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.Groves
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Unions of 2-overlap groves

The union of two 2-overlap groves with a common member is again a 2-overlap grove. A common
member is a taxon set belonging to both families, not merely a taxon occurring in both. This
formalizes the published theorem cited below and makes no claim of independence or priority.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (Theorem 3.18)][fischer2011groves] (not read; unverified), arXiv:1104.2562v1, published in
  Annals of Combinatorics 17 (2013), 295–310.
-/

public section

namespace Domains.Biology.Phylogenetics.Groves

variable {α : Type*} [DecidableEq α]

/-- If two 2-overlap groves have a taxon set in common, the 2-overlap graph of their union
is connected.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Theorem 3.18)][fischer2011groves] (not read; unverified). -/
theorem IsTwoOverlapGrove.union {A B : Finset (Finset α)}
    (hA : IsTwoOverlapGrove A) (hB : IsTwoOverlapGrove B) (h : (A ∩ B).Nonempty) :
    IsTwoOverlapGrove (A ∪ B) := by
  let G : SimpleGraph (Finset α) := .fromRel fun X Y => 2 ≤ (X ∩ Y).card
  have key (S : Finset (Finset α)) :
      IsTwoOverlapGrove S ↔ (G.induce (S : Set (Finset α))).Connected := by
    have hG : twoOverlapGraph S = G.induce (S : Set (Finset α)) := by
      ext X Y
      simp [G, twoOverlapGraph_adj, Finset.inter_comm Y.val]
    rw [isTwoOverlapGrove_iff, hG]
  rw [key] at hA hB ⊢
  rw [Finset.coe_union]
  exact SimpleGraph.induce_union_connected hA.preconnected hB.preconnected (mod_cast h)

end Domains.Biology.Phylogenetics.Groves
