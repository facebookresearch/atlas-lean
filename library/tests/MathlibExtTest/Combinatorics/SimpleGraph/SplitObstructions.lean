/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SplitObstructions
import Mathlib.Combinatorics.SimpleGraph.Hasse

open SimpleGraph

-- Pentagon 0,...,4; vertex 5 sees the whole pentagon, 6 and 7 see none. The edge 56 is
-- present and 57 absent. In particular the graph is disconnected, and its outside vertices
-- are not all isolated or all universal.
private abbrev host := SimpleGraph.fromRel (fun u v : Fin 8 =>
  (u < 5 ∧ v < 5 ∧ (u.val + 1) % 5 = v.val) ∨ (u = 5 ∧ v < 5) ∨ (u = 5 ∧ v = 6))

private def rim : cycleGraph 5 ↪g host where
  toEmbedding := Fin.castLEEmb (by decide)
  map_rel_iff' := by decide +kernel

private lemma membership (v : Fin 8) : v ∈ Set.range rim ↔ v < 5 :=
  (by decide +kernel : ∀ v : Fin 8, (∃ i : Fin 5, rim i = v) ↔ v < 5) v

private lemma avoid : (¬(cycleGraph 4)ᶜ ⊴ host) ∧ ¬cycleGraph 4 ⊴ host := by
  apply pseudoSplit_iff_split_or_pentagon.mpr; right; refine ⟨rim, ?_, ?_, ?_⟩
  · have eq : {x | ∀ i, host.Adj x (rim i)} = ({5} : Set (Fin 8)) := by
      ext x; exact (by decide +kernel : ∀ x : Fin 8, (∀ i, host.Adj x (rim i)) ↔ x = 5) x
    rw [eq]; simp
  · have eq : {x | ∀ i, ¬host.Adj x (rim i)} = ({6, 7} : Set (Fin 8)) := by
      ext x; exact (by decide +kernel : ∀ x : Fin 8, (∀ i, ¬host.Adj x (rim i)) ↔ x = 6 ∨ x = 7) x
    rw [eq]; intro i hi j hj ne; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
  · intro v out; rw [membership] at out
    exact (by decide +kernel : ∀ v : Fin 8, ¬v < 5 →
      (∀ i, host.Adj v (rim i)) ∨ ∀ i, ¬host.Adj v (rim i)) v out

-- The graph is not split, and exactly the five rim deletions can repair it.
example : (¬∃ S : Set (Fin 8), host.IsClique S ∧ host.IsIndepSet Sᶜ) ∧
    ∀ v : Fin 8, (∃ S : Set ↥({v}ᶜ : Set (Fin 8)), (host.induce {v}ᶜ).IsClique S ∧
      (host.induce {v}ᶜ).IsIndepSet Sᶜ) ↔ v < 5 :=
  ⟨fun split => (splitPartition_iff_forbidden_induced.mp split).2.2 ⟨rim⟩,
    fun v => (splitPartition_delete_iff_mem_pentagon rim avoid.1 avoid.2 v).trans (membership v)⟩

example (p : cycleGraph 5 ↪g host) : Set.range p = {v | v < 5} := by
  rw [pentagon_range_eq_of_no_twoEdges_no_square avoid.1 avoid.2 p rim]
  exact Set.ext membership

-- P₄ is split, although a maximum clique chosen without the degree-sum tie-break can
-- leave an edge: its middle pair gives a split partition and its first pair does not.
example : let G := pathGraph 4
    (¬(cycleGraph 4)ᶜ ⊴ G) ∧ (¬cycleGraph 4 ⊴ G) ∧ (¬cycleGraph 5 ⊴ G) ∧
      ¬G.IsIndepSet (({0, 1} : Finset (Fin 4))ᶜ : Finset (Fin 4)) := by
  let G := pathGraph 4
  have clique : G.IsClique ({1, 2} : Finset (Fin 4)) := by decide
  have stable : G.IsIndepSet (({1, 2} : Finset (Fin 4))ᶜ : Finset (Fin 4)) := by decide
  have split : ∃ S : Set (Fin 4), G.IsClique S ∧ G.IsIndepSet Sᶜ :=
    ⟨↑({1, 2} : Finset (Fin 4)), clique, by simpa only [Finset.coe_compl] using stable⟩
  obtain ⟨nm, nc, np⟩ := splitPartition_iff_forbidden_induced.mp split
  exact ⟨nm, nc, np, by decide⟩

example : let G := pathGraph 4
    G.IsMaximumClique ({0, 1} : Finset (Fin 4)) ∧
      (∑ v ∈ ({0, 1} : Finset (Fin 4)), G.degree v) <
        ∑ v ∈ ({1, 2} : Finset (Fin 4)), G.degree v := by
  refine ⟨⟨by decide, ?_⟩, by decide⟩
  exact (by decide +kernel : ∀ S : Finset (Fin 4), (pathGraph 4).IsClique S → S.card ≤ 2)
