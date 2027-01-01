/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
import Mathlib.Tactic.FinCases

/-! Tests for binary phylogenetic networks with few reticulations: two concrete networks with
one reticulation vertex, one tree-child but not normal, one normal, with their reticulation and
leaf counts. -/

namespace DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCounts

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

variable {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]

/-- A relation that holds on every edge and absorbs an edge on the right holds on every
directed path of positive length. -/
private theorem transGen_le {α : Type*} {r R : α → α → Prop} (hstep : ∀ a b, r a b → R a b)
    (htail : ∀ a b c, R a b → r b c → R a c) {a b : α} (h : Relation.TransGen r a b) : R a b := by
  induction h with
  | single h => exact hstep _ _ h
  | tail _ hbc ih => exact htail _ _ _ ih hbc

/-- The in-degree as the number of vertices with an edge into the vertex. -/
private theorem inDegree_eq (v : Fin n) :
    inDegree G v = (Finset.univ.filter fun u => G.Adj u v).card := by
  rw [inDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The out-degree as the number of vertices with an edge out of the vertex. -/
private theorem outDegree_eq (v : Fin n) :
    Digraph.SecondNeighborhood.outDegree G v = (Finset.univ.filter fun w => G.Adj v w).card := by
  change Nat.card {w : Fin n // G.Adj v w} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The number of reticulation vertices as a count over the vertices. -/
private theorem reticulationCount_eq :
    reticulationCount G =
      (Finset.univ.filter fun v => (Finset.univ.filter fun u => G.Adj u v).card = 2).card := by
  classical
  rw [reticulationCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext v
  simp [IsReticulation, inDegree_eq]

/-- The number of leaves as a count over the vertices. -/
private theorem leafCount_eq :
    leafCount G =
      (Finset.univ.filter fun v => (Finset.univ.filter fun w => G.Adj v w).card = 0).card := by
  classical
  rw [leafCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext v
  simp [outDegree_eq]

/-! ### A tree-child network that is not normal

The network on five vertices with root `0`, tree vertex `1`, reticulation `2` and leaves `3`
and `4`, and edges `0 → 1`, `0 → 2`, `1 → 2`, `1 → 3`, `2 → 4`. The edge `0 → 2` is a shortcut
of the path `0 → 1 → 2`, so the network is not normal. -/

/-- The five-vertex tree-child network. -/
def shortcut : Digraph (Fin 5) where
  Adj u v := ((u : ℕ), (v : ℕ)) ∈ [(0, 1), (0, 2), (1, 2), (1, 3), (2, 4)]

instance : DecidableRel shortcut.Adj := fun u v =>
  inferInstanceAs (Decidable (((u : ℕ), (v : ℕ)) ∈ _))

private theorem shortcut_reachable : ∀ v, Relation.ReflTransGen shortcut.Adj 0 v := by
  intro v
  fin_cases v
  · exact .refl
  · exact Relation.ReflTransGen.single (by decide : shortcut.Adj 0 1)
  · exact Relation.ReflTransGen.single (by decide : shortcut.Adj 0 2)
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (by decide : shortcut.Adj 0 1))
      (by decide : shortcut.Adj 1 3)
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (by decide : shortcut.Adj 0 2))
      (by decide : shortcut.Adj 2 4)

private theorem shortcut_isNetwork : IsNetwork shortcut 0 := by
  have htop : shortcut.IsTopologicalOrder (finCongr (Fintype.card_fin 5).symm) := by
    intro u v h
    revert h
    revert u v
    decide
  refine ⟨htop.isAcyclic, shortcut_reachable, ?_, ?_, ?_⟩
  · simp [inDegree_eq]; decide
  · simp [outDegree_eq]; decide
  · intro v _
    simp only [inDegree_eq, outDegree_eq]
    revert v
    decide

example : IsTreeChild shortcut 0 := by
  refine ⟨shortcut_isNetwork, ?_⟩
  intro v hv
  simp only [outDegree_eq] at hv
  revert hv
  simp only [IsReticulation, inDegree_eq]
  revert v
  decide

example : reticulationCount shortcut = 1 := by rw [reticulationCount_eq]; decide

example : leafCount shortcut = 2 := by rw [leafCount_eq]; decide

/-- The shortcut edge `0 → 2` makes the network fail normality: `0 → 1 → 2` is another path. -/
example : ¬ IsNormal shortcut 0 := fun h =>
  h.2 0 2 1 (by decide) (by decide) (Relation.TransGen.single (by decide))

/-! ### A normal network

The network on seven vertices with root `0`, tree vertices `1` and `2`, reticulation `3` and
leaves `4`, `5` and `6`, and edges `0 → 1`, `0 → 2`, `1 → 3`, `1 → 4`, `2 → 3`, `2 → 5`,
`3 → 6`. -/

/-- The seven-vertex normal network. -/
def normalNet : Digraph (Fin 7) where
  Adj u v := ((u : ℕ), (v : ℕ)) ∈ [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6)]

instance : DecidableRel normalNet.Adj := fun u v =>
  inferInstanceAs (Decidable (((u : ℕ), (v : ℕ)) ∈ _))

/-- The pairs a directed path of positive length joins in `normalNet`. -/
private theorem transGen_normalNet {u v : Fin 7} (h : Relation.TransGen normalNet.Adj u v) :
    ((u : ℕ), (v : ℕ)) ∈
      [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 6),
        (2, 3), (2, 5), (2, 6), (3, 6)] := by
  refine transGen_le (R := fun a b : Fin 7 => ((a : ℕ), (b : ℕ)) ∈
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 6),
      (2, 3), (2, 5), (2, 6), (3, 6)]) ?_ ?_ h
  · decide
  · decide

private theorem normalNet_reachable : ∀ v, Relation.ReflTransGen normalNet.Adj 0 v := by
  intro v
  fin_cases v
  · exact .refl
  · exact Relation.ReflTransGen.single (by decide : normalNet.Adj 0 1)
  · exact Relation.ReflTransGen.single (by decide : normalNet.Adj 0 2)
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (by decide : normalNet.Adj 0 1))
      (by decide : normalNet.Adj 1 3)
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (by decide : normalNet.Adj 0 1))
      (by decide : normalNet.Adj 1 4)
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (by decide : normalNet.Adj 0 2))
      (by decide : normalNet.Adj 2 5)
  · exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (by decide : normalNet.Adj 0 1))
        (by decide : normalNet.Adj 1 3))
      (by decide : normalNet.Adj 3 6)

example : IsNormal normalNet 0 := by
  have htop : normalNet.IsTopologicalOrder (finCongr (Fintype.card_fin 7).symm) := by
    intro u v h
    revert h
    revert u v
    decide
  refine ⟨⟨⟨htop.isAcyclic, normalNet_reachable, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp [inDegree_eq]; decide
  · simp [outDegree_eq]; decide
  · intro v _
    simp only [inDegree_eq, outDegree_eq]
    revert v
    decide
  · intro v hv
    simp only [outDegree_eq] at hv
    revert hv
    simp only [IsReticulation, inDegree_eq]
    revert v
    decide
  · intro u v w huv huw hwv
    have hmem := transGen_normalNet hwv
    clear hwv
    revert huv huw hmem
    revert u v w
    decide

example : reticulationCount normalNet = 1 := by rw [reticulationCount_eq]; decide

example : leafCount normalNet = 3 := by rw [leafCount_eq]; decide

end DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCounts

open PhylogeneticNetwork

-- Two reticulations precede the third: this is a counterexample for general networks only.
example : fiveLeafNetwork.Adj 7 9 ∧ fiveLeafNetwork.Adj 8 9 ∧
    degrees fiveLeafNetwork 7 = (2, 1) ∧ degrees fiveLeafNetwork 9 = (2, 1) := by
  simp only [degrees, DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCounts.inDegree_eq,
    DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCounts.outDegree_eq]
  decide

example : Nat.card ((Equiv.Perm (Fin 5)) ⧸
    Equiv.Perm.inducedOn fiveLeafNetwork.Adj fiveLeaves) = 15 :=
  fiveLeaf_labelling_counterexample.2.2.2.2.1
