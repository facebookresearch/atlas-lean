/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.EdgesBetweenCycles
import MathlibExt.GraphTheory.RegularDiracCyclic.CycleDichotomy
import MathlibExt.GraphTheory.RegularDiracCyclic.IndependentSuccessors
import MathlibExt.Combinatorics.SimpleGraph.MinDegreePathsCycles
import MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanCycleSpace
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Stability near the Dirac degree threshold

This integer form of stability gives either a Hamiltonian cycle, an independent set, or two
disjoint sets with at most one crossing edge per vertex on average. The size loss is explicit.

## References

* [N. Draganić, P. Keevash and A. Müyesser, *Cyclic subsets in regular Dirac graphs*
  (§3.1, Theorem 3.1)][draganic2025cyclic] states the related stability trichotomy.
-/

namespace SimpleGraph

open Finset

/-- Suppose an `m`-vertex nonempty graph has minimum degree at least `d ≥ 3`, with `2m ≤ 5d`.
For any `t` with `t + m ≤ 3d` and `t + 3 ≤ d`, the graph is Hamiltonian, has an independent
`t`-set, or has two disjoint `t`-sets with at most `t` edges between them. -/
public theorem dirac_stability_cut {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V)
    [DecidableRel G.Adj] {d t : ℕ} (hd : 3 ≤ d) (hdeg : ∀ v, d ≤ G.degree v)
    (hnear : 2 * Fintype.card V ≤ 5 * d) (hi : t + Fintype.card V ≤ 3 * d) (ht : t + 3 ≤ d) :
    G.IsHamiltonian ∨ (∃ A : Finset V, A.card = t ∧ G.IsIndepSet (A : Set V)) ∨
      ∃ A B : Finset V, A.card = t ∧ B.card = t ∧ Disjoint A B ∧ (G.interedges A B).card ≤ t := by
  by_cases hham : G.IsHamiltonian
  · exact Or.inl hham
  right
  have hmin := G.le_minDegree_of_forall_le_degree d hdeg
  obtain ⟨_, c₀, hc₀, _⟩ := G.exists_path_and_cycle_of_minDegree.2 (by omega)
  obtain ⟨a, c, hc⟩ := Walk.exists_isLongestCycle c₀ hc₀
  obtain ⟨u, hu⟩ : ∃ z, z ∉ c.support := by
    by_contra! hall
    exact hham ((Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
      ⟨hc.1, hall⟩).isHamiltonian)
  obtain hl | ⟨b, s, hs, hds, hdis⟩ := hc.twice_degree_le_or_disjoint_cycle ⟨u, hu⟩ hd hdeg
  · obtain ⟨S, hS, hcard⟩ := hc.exists_indepSet_card_cycle_neighbors hu
    have hcomp := card_add_card_compl c.support.toFinset
    rw [StatMech.Lattice.jcs_support_card c hc.1] at hcomp
    have hsub : G.neighborFinset u \ c.support.toFinset ⊆ c.support.toFinsetᶜ :=
      fun _ h ↦ mem_compl.mpr (mem_sdiff.mp h).2
    have hb := card_le_card hsub
    have hpart := card_inter_add_card_sdiff (G.neighborFinset u) c.support.toFinset
    rw [G.card_neighborFinset_eq_degree] at hpart
    have hdu := hdeg u
    obtain ⟨A, hAS, hA⟩ := exists_subset_card_eq (show t ≤ S.card by omega)
    exact Or.inl ⟨A, hA, fun _ hx _ hy hne ↦ hS (hAS hx) (hAS hy) hne⟩
  · have hCJ : Disjoint c.support.toFinset s.support.toFinset :=
      Finset.disjoint_left.mpr fun _ hx hy ↦
        hdis (List.mem_toFinset.mp hy) (List.mem_toFinset.mp hx)
    have hsum := card_le_univ (c.support.toFinset ∪ s.support.toFinset)
    have hslen := StatMech.Lattice.jcs_support_card s hs
    rw [card_union_of_disjoint hCJ, StatMech.Lattice.jcs_support_card c hc.1, hslen] at hsum
    have hsl := hc.2 b s hs
    obtain ⟨A, hA, hsize, hcross⟩ := hc.exists_sparse_subset_of_disjoint_cycle hs hdis (by omega)
    obtain ⟨B, hB, hBt⟩ := exists_subset_card_eq (show t ≤ s.support.toFinset.card by omega)
    obtain ⟨A', hAA, hAt⟩ := exists_subset_card_eq (show t ≤ A.card by omega)
    right
    refine ⟨A', B, hAt, hBt, hCJ.mono (hAA.trans hA) hB, ?_⟩
    have hmono := card_le_card (G.interedges_mono (s₁ := A') Subset.rfl hB)
    exact hAt ▸ hmono.trans (hcross A' hAA)

/-- In the near-half-degree regime of `dirac_stability_cut`, Hamiltonicity follows if every
pair of `t`-sets, not necessarily disjoint, has more than `t` ordered adjacent pairs. -/
public theorem isHamiltonian_of_large_cuts {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d t : ℕ} (hd : 3 ≤ d)
    (hdeg : ∀ v, d ≤ G.degree v) (hnear : 2 * Fintype.card V ≤ 5 * d)
    (hi : t + Fintype.card V ≤ 3 * d) (ht : t + 3 ≤ d)
    (hcut : ∀ A B : Finset V, A.card = t → B.card = t → t < (G.interedges A B).card) :
    G.IsHamiltonian := by
  rcases G.dirac_stability_cut hd hdeg hnear hi ht with hh | ⟨A, hA, hI⟩ | ⟨A, B, hA, hB, _, he⟩
  · exact hh
  · have he : G.interedges A A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e h
      obtain ⟨hx, hy, hxy⟩ := G.mem_interedges_iff.mp h
      exact hI hx hy hxy.ne hxy
    have hpos := hcut A A hA hA
    simp [he] at hpos
  · exact (not_lt_of_ge he (hcut A B hA hB)).elim

end SimpleGraph
