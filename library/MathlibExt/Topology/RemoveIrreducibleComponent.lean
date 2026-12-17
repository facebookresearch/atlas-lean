/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Connected.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Topology.Connected.Clopen

/-!
# Removing an irreducible component

* `exists_mem_irreducibleComponents_isConnected_sUnion_sdiff_singleton`: a connected space with
  finitely many, and more than one, irreducible components has one whose removal leaves the union
  of the others connected.

The intersection graph of the irreducible components is connected, and a finite connected graph
with more than one vertex has a vertex whose removal keeps it connected
(`SimpleGraph.Connected.exists_connected_induce_compl_singleton_of_finite_nontrivial`).

Reference: the Stacks project, Topology, Lemma 5.8.17 (Tag 0GM3).
-/

@[expose] public section

variable {X : Type*} [TopologicalSpace X]

-- The intersection graph of the irreducible components: two distinct components are adjacent
-- when they meet.
private def componentGraph (X : Type*) [TopologicalSpace X] :
    SimpleGraph (irreducibleComponents X) where
  Adj Z W := Z ≠ W ∧ ((Z : Set X) ∩ W).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

-- For a connected space with finitely many irreducible components, that graph is connected.
private theorem componentGraph_connected [ConnectedSpace X]
    (hfin : (irreducibleComponents X).Finite) : (componentGraph X).Connected := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let Z₀ : irreducibleComponents X :=
    ⟨irreducibleComponent x₀, irreducibleComponent_mem_irreducibleComponents x₀⟩
  have : Nonempty (irreducibleComponents X) := ⟨Z₀⟩
  refine SimpleGraph.Connected.mk fun Z W => ?_
  suffices h : ∀ W, (componentGraph X).Reachable Z₀ W from (h Z).symm.trans (h W)
  -- the union of the components reachable from `Z₀` is open and closed
  let A : Set X := ⋃ W ∈ {W | (componentGraph X).Reachable Z₀ W}, (W : Set X)
  let B : Set X := ⋃ W ∈ {W | ¬ (componentGraph X).Reachable Z₀ W}, (W : Set X)
  have hfin' : (Set.univ : Set (irreducibleComponents X)).Finite := by
    have := hfin.to_subtype
    exact Set.finite_univ
  have hclosed : ∀ W : irreducibleComponents X, IsClosed (W : Set X) := fun W =>
    isClosed_of_mem_irreducibleComponents _ W.2
  have hA : IsClosed A := (hfin'.subset (Set.subset_univ _)).isClosed_biUnion fun W _ => hclosed W
  have hB : IsClosed B := (hfin'.subset (Set.subset_univ _)).isClosed_biUnion fun W _ => hclosed W
  have hcov : ∀ x : X, ∃ W : irreducibleComponents X, x ∈ (W : Set X) := fun x =>
    ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩
  have hAB : Aᶜ = B := by
    ext x
    simp only [A, B, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists,
      not_and]
    constructor
    · intro h
      obtain ⟨W, hW⟩ := hcov x
      exact ⟨W, fun hr => h W hr hW, hW⟩
    · rintro ⟨W, hW, hxW⟩ V hV hxV
      refine hW (hV.trans ?_)
      by_cases hVW : V = W
      · rw [hVW]
      · exact SimpleGraph.Adj.reachable ⟨hVW, x, hxV, hxW⟩
  have hclopen : IsClopen A := ⟨hA, isClosed_compl_iff.1 (hAB ▸ hB)⟩
  have hAuniv : A = Set.univ := by
    rcases isClopen_iff.1 hclopen with h | h
    · obtain ⟨z, hz⟩ := (Z₀.2.1).nonempty
      have : z ∈ A := Set.mem_biUnion (show Z₀ ∈ {W | (componentGraph X).Reachable Z₀ W} from
        SimpleGraph.Reachable.refl _) hz
      rw [h] at this
      exact absurd this (Set.notMem_empty _)
    · exact h
  intro W
  obtain ⟨w, hw⟩ := (W.2.1).nonempty
  have : w ∈ A := hAuniv ▸ Set.mem_univ w
  simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at this
  obtain ⟨V, hV, hwV⟩ := this
  by_cases hVW : V = W
  · rwa [← hVW]
  · exact hV.trans (SimpleGraph.Adj.reachable ⟨hVW, w, hwV, hw⟩)

/-- **Removing an irreducible component.** Let `X` be a connected topological space with finitely
many irreducible components, and more than one. Then there is an irreducible component `Z` such
that the union of the other irreducible components is connected. -/
theorem exists_mem_irreducibleComponents_isConnected_sUnion_sdiff_singleton [ConnectedSpace X]
    (hfin : (irreducibleComponents X).Finite) (hnt : (irreducibleComponents X).Nontrivial) :
    ∃ Z ∈ irreducibleComponents X, IsConnected (⋃₀ (irreducibleComponents X \ {Z})) := by
  have : Finite (irreducibleComponents X) := hfin.to_subtype
  have : Nontrivial (irreducibleComponents X) := Set.nontrivial_coe_sort.2 hnt
  obtain ⟨Z, hZ⟩ :=
    (componentGraph_connected hfin).exists_connected_induce_compl_singleton_of_finite_nontrivial
  refine ⟨Z, Z.2, ?_⟩
  have heq : ⋃₀ (irreducibleComponents X \ {(Z : Set X)}) =
      ⋃ i : ({Z}ᶜ : Set (irreducibleComponents X)), ((i : irreducibleComponents X) : Set X) := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨W, ⟨hW, hWZ⟩, hx⟩
      exact ⟨⟨⟨W, hW⟩, fun h => hWZ (congrArg Subtype.val h)⟩, hx⟩
    · rintro ⟨⟨W, hW⟩, hx⟩
      exact ⟨W, ⟨W.2, fun h => hW (Subtype.ext h)⟩, hx⟩
  rw [heq]
  obtain ⟨i₀⟩ := hZ.nonempty
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := ((i₀ : irreducibleComponents X).2.1).nonempty
    exact ⟨x, Set.mem_iUnion.2 ⟨i₀, hx⟩⟩
  · refine IsPreconnected.iUnion_of_reflTransGen
      (fun i => (IsIrreducible.isConnected (i : irreducibleComponents X).2.1).isPreconnected)
      fun i j => ?_
    have h := (SimpleGraph.reachable_iff_reflTransGen i j).1 (hZ.preconnected i j)
    exact Relation.ReflTransGen.mono (fun a b hab => hab.2) i j h
