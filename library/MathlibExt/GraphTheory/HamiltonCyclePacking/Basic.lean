/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Families of edge-disjoint Hamilton cycles
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open SimpleGraph

/-- A family of `r` pairwise edge-disjoint Hamiltonian spanning subgraphs of `G`. -/
def HasHamPacking {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∃ C : Fin r → SimpleGraph (Fin n), (∀ i, (C i).IsHamiltonian) ∧ (∀ i, C i ≤ G) ∧
    ∀ i j, i ≠ j → Disjoint (C i) (C j)

/-- On at least three vertices, `r` pairwise edge-disjoint Hamiltonian spanning subgraphs give
`r` Hamiltonian closed walks with pairwise disjoint edge lists. -/
theorem HasHamPacking.exists_walks {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)} {r : ℕ}
    (h : HasHamPacking G r) :
    ∃ (v : Fin r → Fin n) (C : ∀ i, G.Walk (v i) (v i)), (∀ i, (C i).IsHamiltonianCycle) ∧
      ∀ i j, i ≠ j → ∀ e ∈ (C i).edges, e ∉ (C j).edges := by
  obtain ⟨C, hham, hle, hdis⟩ := h
  have hcard : Fintype.card (Fin n) ≠ 1 := by rw [Fintype.card_fin]; omega
  choose v w hw using fun i => hham i hcard
  refine ⟨v, fun i => (w i).mapLe (hle i), fun i => (hw i).map Function.bijective_id,
    fun i j hij f hf hf' => ?_⟩
  rw [Walk.edges_mapLe_eq_edges] at hf hf'
  exact Set.disjoint_left.mp (disjoint_edgeSet.mpr (hdis i j hij))
    ((w i).edges_subset_edgeSet hf) ((w j).edges_subset_edgeSet hf')

/-- A finite connected simple graph in which every vertex has exactly two neighbours is
Hamiltonian. -/
theorem isHamiltonian_of_connected {V : Type*} [Fintype V] [DecidableEq V] {C : SimpleGraph V}
    (hc : C.Connected) (h2 : ∀ v, (C.neighborSet v).ncard = 2) : C.IsHamiltonian := by
  intro _
  obtain ⟨v⟩ := hc.nonempty
  have hcyc : C.IsCycles := fun x _ => h2 x
  have hne : (C.neighborSet v).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), h2]; norm_num
  obtain ⟨p, hp, hsupp⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := C.connectedComponentMk v) (v := v) rfl hne
  refine ⟨v, p, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp, fun x => ?_⟩⟩
  rw [← Walk.mem_verts_toSubgraph, hsupp]
  exact ConnectedComponent.eq.mpr (hc.preconnected x v)

/-- Every graph admits the empty packing of Hamiltonian spanning subgraphs. -/
theorem hasHamPacking_zero {n : ℕ} (G : SimpleGraph (Fin n)) : HasHamPacking G 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
