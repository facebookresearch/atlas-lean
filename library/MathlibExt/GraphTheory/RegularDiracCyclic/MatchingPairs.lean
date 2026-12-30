/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.CrossMatching

/-!
# Vertex sets of disjoint matching edges

Representing matching edges by two-element sets preserves their count and disjointness, so
finite subset estimates apply without choosing orientations.
-/

open Finset
namespace SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The edge vertex sets of a matching are disjoint pairs, without any loss in cardinality. -/
public theorem Subgraph.IsMatching.exists_pair_family [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph}
    (hM : M.IsMatching) : ∃ F : Finset (Finset V), F.card = M.edgeSet.ncard ∧
      (F : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ E ∈ F, ∃ x y, M.Adj x y ∧ E = {x, y} := by
  classical
  let finV : Fintype V := Fintype.ofFinite V
  let D := M.edgeSet.toFinset
  let f (e : Sym2 V) := e.toFinset
  have hinj : Function.Injective f := fun x y h ↦ Sym2.ext fun v ↦ by
    simpa only [← Sym2.mem_toFinset] using (show v ∈ f x ↔ v ∈ f y by rw [h])
  refine ⟨D.image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj]
    exact (Set.toFinset_card _).trans (Set.fintypeCard_eq_ncard _)
  · intro A ha B hb hne
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
    apply Finset.disjoint_left.mpr
    intro z hz hzt
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hz)
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hzt)
    have h1 : M.Adj z x := Set.mem_toFinset.mp he
    have h2 : M.Adj z y := Set.mem_toFinset.mp ht
    exact hne (hM.eq_of_adj_left h1 h2 ▸ rfl)
  · intro E hE
    obtain ⟨e, heD, rfl⟩ := mem_image.mp hE
    have eM : e ∈ M.edgeSet := Set.mem_toFinset.mp heD
    induction e using Sym2.inductionOn with
    | _ x y => exact ⟨x, y, eM, Sym2.toFinset_mk_eq⟩

/-- A regular Dirac graph has disjoint crossing pairs represented by their vertex sets, with
at least the minimum of the two side sizes and `⌊√n⌋` pairs. -/
public theorem exists_crossing_pair_family (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (hm : Fintype.card V = 2 * n) (hreg : ∀ v, G.degree v = n + 1) (A : Finset V) :
    ∃ F : Finset (Finset V), min n.sqrt (min A.card Aᶜ.card) ≤ F.card ∧
      (F : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ E ∈ F, ∃ x ∈ A, ∃ y ∈ Aᶜ, G.Adj x y ∧ E = {x, y} := by
  obtain ⟨M, hM, hsize⟩ := G.exists_large_crossing_matching hm hreg A
  obtain ⟨F, hF, hd, hp⟩ := hM.exists_pair_family
  refine ⟨F, hF.symm ▸ hsize, hd, ?_⟩
  intro E he
  obtain ⟨x, y, hxy, hE⟩ := hp E he
  have h := M.adj_sub hxy
  rcases h.2 with h | h
  · exact ⟨x, h.1, y, mem_compl.mpr h.2, (M.adj_sub hxy).1, hE⟩
  · exact ⟨y, h.2, x, mem_compl.mpr h.1, (M.adj_sub hxy).1.symm, hE.trans (pair_comm ..)⟩

end SimpleGraph
