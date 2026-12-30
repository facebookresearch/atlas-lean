/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Cycle supports and induced subgraphs

The vertex sets of simple cycles are exactly the Hamiltonian induced vertex sets of size at least
three. The size restriction excludes the singleton convention for Hamiltonicity.
-/

namespace SimpleGraph

/-- A finite vertex set supports a cycle exactly when it has at least three vertices and
its induced graph is Hamiltonian. -/
public theorem exists_cycle_support_eq_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} :
    (∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.support.toFinset = S) ↔
      3 ≤ S.card ∧ (G.induce (S : Set V)).IsHamiltonian := by
  constructor
  · rintro ⟨a, w, hw, hS⟩
    have incl (x : V) (hx : x ∈ w.support) : x ∈ (S : Set V) := by
      simpa only [← hS, Finset.mem_coe, List.mem_toFinset] using hx
    have hcyc : (w.induce (S : Set V) incl).IsHamiltonianCycle := by
      apply Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
      refine ⟨Walk.isCycle_induce.mpr hw, fun x ↦ ?_⟩
      have hmem (y : V) (hy : y ∈ S) : y ∈ w.support := by
        rwa [← hS, List.mem_toFinset] at hy
      rw [Walk.support_induce w incl, List.mem_attachWith]
      exact hmem x x.property
    refine ⟨?_, fun _ ↦ ⟨_, _, hcyc⟩⟩
    exact (hcyc.isCycle.three_le_length.trans_eq hcyc.length_eq).trans_eq (Fintype.card_coe S)
  · rintro ⟨hsize, hham⟩
    have hc : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
    obtain ⟨a, w, hw⟩ := hham (by omega)
    let f := Embedding.induce (G := G) (S : Set V)
    refine ⟨f.toHom a, w.map f.toHom, hw.isCycle.map f.injective, ?_⟩
    ext x
    rw [List.mem_toFinset, Walk.support_map f.toHom w, List.mem_map]
    constructor
    · rintro ⟨v, _, rfl⟩
      exact v.property
    · intro hx
      exact ⟨⟨x, hx⟩, hw.mem_support _, rfl⟩

end SimpleGraph
