/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.AbsorbingCut
import MathlibExt.GraphTheory.RegularDiracCyclic.InducedRectangle

/-!
# Absorbing a matching in an induced subgraph

Restrict the endpoints of a matching and the two cut parts to a common vertex subtype. The
cross-degree, edge deficit and cardinality conditions then give Hamiltonicity on that subtype.
-/

namespace SimpleGraph
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A sampled cut `X,Y` with union `S` is Hamiltonian on `S` if its deficit and cross-degrees
satisfy the dense-cut criterion and a disjoint internal matching can absorb the excess. -/
public theorem isHamiltonian_induce_of_absorbable {S X Y : Finset V} (hs : 3 ≤ S.card)
    (hpart : X ∪ Y = S) (hdis : Disjoint X Y) {t L : ℕ} (heq : X.card = Y.card + t)
    (ht : t < Y.card)
    (hmiss : 2 * (X.card * Y.card - (G.interedges X Y).card) ≤ L * (Y.card - t))
    (hx : ∀ v ∈ X, L + 1 ≤ (G.neighborFinset v ∩ Y).card)
    (hy : ∀ v ∈ Y, L + t + 1 ≤ (G.neighborFinset v ∩ X).card)
    {F : Finset (Finset V)} (hd : (F : Set (Finset V)).PairwiseDisjoint id)
    (hf : ∀ E ∈ F, E ⊆ X ∧ ∃ x y, G.Adj x y ∧ E = {x, y}) (hF : t ≤ F.card) :
    (G.induce (S : Set V)).IsHamiltonian := by
  classical
  obtain ⟨D, hDF, hD⟩ := exists_subset_card_eq hF
  let res (A : Finset V) := A.subtype (fun v ↦ v ∈ (S : Set V))
  let e := Function.Embedding.subtype (fun v : V ↦ v ∈ (S : Set V))
  let H := G.induce (S : Set V)
  have subX : X ⊆ S := hpart ▸ subset_union_left
  have subY : Y ⊆ S := hpart ▸ subset_union_right
  have back (A : Finset V) (hA : A ⊆ S) : (res A).map e = A := subtype_map_of_mem hA
  have hc (A : Finset V) (hA : A ⊆ S) : (res A).card = A.card := by
    simpa only [card_map] using congrArg Finset.card (back A hA)
  have split : (res X)ᶜ = res Y := by
    ext z
    have hmem : z.val ∈ X ∪ Y := hpart.symm ▸ z.property
    have hn : z.val ∈ X → z.val ∈ Y → False := fun hx hy ↦ Finset.disjoint_left.mp hdis hx hy
    simp only [mem_compl, res, mem_subtype]
    exact ⟨fun h ↦ (mem_union.mp hmem).resolve_left h, fun h hx ↦ hn hx h⟩
  let M := D.image res
  have inc {E} (hE : E ∈ D) : E ⊆ S := (hf E (hDF hE)).1.trans subX
  have hM : M.card = t := by
    rw [show M = _ from rfl, card_image_of_injOn, hD]
    intro P hP Q hQ he
    exact (back P (inc hP)).symm.trans ((congrArg (map e) he).trans (back Q (inc hQ)))
  have hr (B : Finset V) (hB : B ⊆ S) (v : (S : Set V)) :
      (H.neighborFinset v ∩ res B).card = (G.neighborFinset v.val ∩ B).card := by
    have hh : (H.neighborFinset v ∩ res B).map e = G.neighborFinset v.val ∩ B := by
      ext x
      constructor
      · intro h
        obtain ⟨y, hy, rfl⟩ := mem_map.mp h
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
          ((H.mem_neighborFinset _ _).mp (mem_inter.mp hy).1),
          mem_subtype.mp (mem_inter.mp hy).2⟩
      · intro h
        obtain ⟨hx, hb⟩ := mem_inter.mp h
        let y : (S : Set V) := ⟨x, hB hb⟩
        exact mem_map.mpr ⟨y, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr
          ((G.mem_neighborFinset _ _).mp hx),
          mem_subtype.mpr hb⟩, rfl⟩
    simpa only [card_map] using congrArg Finset.card hh
  have hdegA (v) (hv : v ∈ res X) : L + 1 ≤ (H.neighborFinset v ∩ (res X)ᶜ).card := by
    rw [split, hr Y subY]
    exact hx v.val (mem_subtype.mp hv)
  have hdegB (v) (hv : v ∈ (res X)ᶜ) : L + M.card + 1 ≤ (H.neighborFinset v ∩ res X).card := by
    rw [hM, hr X subX]
    rw [split] at hv
    exact hy v.val (mem_subtype.mp hv)
  have hcross := G.card_interedges_induce_map S (res X) (res Y)
  change (H.interedges (res X) (res Y)).card =
    (G.interedges ((res X).map e) ((res Y).map e)).card at hcross
  rw [back X subX, back Y subY] at hcross
  apply H.isHamiltonian_of_dense_cross_pairs (res X) M
    (by exact hs.trans_eq (Fintype.card_coe S).symm)
    (by rw [split, hc X subX, hc Y subY, hM, heq]) (by rw [split, hc Y subY, hM]; exact ht) _ _
    (by rw [split, hc X subX, hc Y subY, hM, hcross]; exact hmiss) hdegA hdegB
  · intro P hP Q hQ hne
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hP
    obtain ⟨W, hW, rfl⟩ := mem_image.mp hQ
    apply Finset.disjoint_left.mpr
    intro z hz hw
    exact Finset.disjoint_left.mp (hd (hDF hU) (hDF hW) (fun eq ↦ hne (congrArg res eq)))
      (mem_subtype.mp hz) (mem_subtype.mp hw)
  · intro E hE
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hE
    obtain ⟨hUX, x, y, hxy, he⟩ := hf U (hDF hU)
    subst U
    let x' : (S : Set V) := ⟨x, subX (hUX (by simp))⟩
    let y' : (S : Set V) := ⟨y, subX (hUX (by simp))⟩
    refine ⟨fun _ h ↦ mem_subtype.mpr (hUX (mem_subtype.mp h)), x', y', hxy, ?_⟩
    ext z
    simp only [res, mem_subtype, mem_insert, mem_singleton]
    change (z.val = x'.val ∨ z.val = y'.val) ↔ z = x' ∨ z = y'
    exact or_congr ⟨Subtype.ext, congrArg Subtype.val⟩ ⟨Subtype.ext, congrArg Subtype.val⟩

end SimpleGraph
