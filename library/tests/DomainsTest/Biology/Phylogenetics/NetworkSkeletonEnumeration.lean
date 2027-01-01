/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.NetworkSkeletonEnumeration

open PhylogeneticNetwork
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts (inDegree)

private theorem inDegree_eq {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    inDegree G v = (G.parentsOf v).card := by
  rw [inDegree, Nat.card_eq_fintype_card, Fintype.card_subtype, Digraph.parentsOf]

private theorem reticulations_fiveLeafNetwork : reticulations fiveLeafNetwork 0 = 3 := by
  rw [reticulations, Finset.filter_congr
    (q := fun v : {v : Fin 15 // v ≠ 0} => (fiveLeafNetwork.parentsOf v.val).card = 2)
    fun v _ => by simp only [inDegree_eq]]
  decide

-- The three incoming-edge choices remain independent even outside the tree-child class.
example : Nat.card {T : Digraph (Fin 15) // T ≤ fiveLeafNetwork ∧ T.IsRootedTree 0} = 8 := by
  rw [card_spanning_skeletons _ _ fiveLeaf_labelling_counterexample.1,
    reticulations_fiveLeafNetwork]
  decide

-- A direct edge from the root to the reticulation can coexist with a longer path.
private def shortcut : Digraph (Fin 5) := Digraph.mk' fun u v =>
  decide ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ v = 4))

private instance : DecidableRel shortcut.Adj := inferInstanceAs (DecidableRel (Digraph.mk' _).Adj)

example : TreeChild shortcut ∧ ¬ ShortcutFree shortcut := by
  refine ⟨?_, fun h => h 0 2 (by decide) ⟨1, by decide, Relation.TransGen.single (by decide)⟩⟩
  simp only [TreeChild, inDegree_eq]
  decide
