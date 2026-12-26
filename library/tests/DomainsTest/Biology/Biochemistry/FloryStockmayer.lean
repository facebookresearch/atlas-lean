/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.FloryStockmayer

/-!
# Flory–Stockmayer branching-tree tests

Check the extreme-parameter bond laws, the root and generation-zero cases, an open descendant bond
with the bond to the original root closed, and what the cut, the open bonds and the levels exclude:
the original root, vertices behind closed bonds, and the branch's initial vertex at level one.
-/

open MeasureTheory

namespace DomainsTest.Biology.Biochemistry.FloryStockmayer

open Domains.Biology.Biochemistry.FloryStockmayer

variable {V : Type*} (m : Model V)

example (hm : m.α = 0) : m.bondLaw = Measure.dirac ∅ := by
  simp [Model.bondLaw, hm]

example (hm : m.α = 1) : m.bondLaw = Measure.dirac m.network.edgeSet := by
  simp [Model.bondLaw, hm]

example : m.root ∈ m.rootMolecule ∅ := SimpleGraph.Reachable.refl _

example (bonds : Set (Sym2 V)) (x : m.network.neighborSet m.root) :
    m.generationCount bonds x 0 = 1 := by
  have h : m.openDescendants bonds x ∩ m.generation x 0 = {(x : V)} := by
    ext v
    constructor
    · intro hv
      have hdist : (m.network.deleteIncidenceSet m.root).edist (x : V) v = 0 := by
        simpa only [Model.generation, Set.mem_ofPred_eq, Nat.cast_zero] using hv.2
      exact Set.mem_singleton_iff.mpr
        ((m.network.deleteIncidenceSet m.root).edist_eq_zero_iff.mp hdist).symm
    · intro hv
      have heq := Set.mem_singleton_iff.mp hv
      subst v
      exact ⟨SimpleGraph.Reachable.refl _, by simp [Model.generation]⟩
  simp [Model.generationCount, h]

example (x : m.network.neighborSet m.root) (y : V)
    (h : (m.network.deleteIncidenceSet m.root).Adj (x : V) y) :
    y ∈ m.openDescendants {s((x : V), y)} x ∩ m.generation x 1 := by
  refine ⟨?_, ?_⟩
  · change ((m.network.deleteIncidenceSet m.root).deleteEdges
      ({s((x : V), y)} : Set (Sym2 V))ᶜ).Reachable (x : V) y
    exact (SimpleGraph.deleteEdges_adj.mpr ⟨h, by simp⟩).reachable
  · simpa only [Model.generation, Set.mem_ofPred_eq, Nat.cast_one] using
      (m.network.deleteIncidenceSet m.root).edist_eq_one_iff_adj.mpr h

/-- No bond at the root survives the cut. -/
private theorem not_adj_root (u : V) : ¬ (m.network.deleteIncidenceSet m.root).Adj m.root u :=
  fun h => (SimpleGraph.deleteIncidenceSet_adj.mp h).2.1 rfl

/-- No subgraph of the cut graph reaches the root from a neighbor of the root. -/
private theorem not_reachable_root {H : SimpleGraph V}
    (hH : H ≤ m.network.deleteIncidenceSet m.root) (x : m.network.neighborSet m.root) :
    ¬ H.Reachable (x : V) m.root := by
  intro h
  rcases ((SimpleGraph.reachable_iff_reflTransGen _ _).mp h).cases_tail with h0 | ⟨c, -, hc⟩
  · exact (show m.network.Adj m.root x from x.2).ne h0
  · exact not_adj_root m c (hH hc.symm)

/-- With every bond closed, the open cluster of a branch is its initial vertex alone. -/
private theorem openDescendants_empty (x : m.network.neighborSet m.root) :
    m.openDescendants ∅ x = {(x : V)} := by
  ext v
  change ((m.network.deleteIncidenceSet m.root).deleteEdges (∅ : Set (Sym2 V))ᶜ).Reachable
    (x : V) v ↔ v = x
  rw [Set.compl_empty, SimpleGraph.deleteEdges_univ, SimpleGraph.reachable_bot, eq_comm]

example (bonds : Set (Sym2 V)) (x : m.network.neighborSet m.root) :
    m.root ∉ m.openDescendants bonds x :=
  not_reachable_root m (SimpleGraph.deleteEdges_le _) x

example (x : m.network.neighborSet m.root) (n : ℕ) : m.root ∉ m.generation x n := fun h =>
  ENat.top_ne_natCast n
    ((SimpleGraph.edist_eq_top_of_not_reachable (not_reachable_root m le_rfl x)).symm.trans h)

example (x : m.network.neighborSet m.root) : m.openDescendants ∅ x = {(x : V)} :=
  openDescendants_empty m x

example (x : m.network.neighborSet m.root) : (x : V) ∉ m.generation x 1 := by
  simp [Model.generation]

example (x : m.network.neighborSet m.root) : m.generationCount ∅ x 1 = 0 := by
  have hx : (x : V) ∉ m.generation x 1 := by simp [Model.generation]
  simp [Model.generationCount, openDescendants_empty, Set.singleton_inter_eq_empty.mpr hx]

example : m.rootMolecule ∅ = {m.root} := by
  ext v
  change (m.network.deleteEdges (∅ : Set (Sym2 V))ᶜ).Reachable m.root v ↔ v = m.root
  rw [Set.compl_empty, SimpleGraph.deleteEdges_univ, SimpleGraph.reachable_bot, eq_comm]

example (x : m.network.neighborSet m.root) : (x : V) ∈ m.rootMolecule {s(m.root, x)} :=
  (SimpleGraph.deleteEdges_adj.mpr ⟨x.2, by simp⟩).reachable

end DomainsTest.Biology.Biochemistry.FloryStockmayer
