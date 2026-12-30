/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Ordered edges in an induced graph

Restricting a rectangle does not increase its number of nonadjacent ordered pairs. Passing to the
underlying vertices preserves the edge count of an induced rectangle.
-/

open Finset
namespace SimpleGraph

/-- An induced rectangle and the rectangle on the underlying vertex values have equal
ordered edge counts, including when the two vertex sets overlap. -/
public theorem card_interedges_induce_map {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (A B : Finset ↥(S : Set V)) :
    ((G.induce (S : Set V)).interedges A B).card =
      (G.interedges (A.map (Function.Embedding.subtype _))
        (B.map (Function.Embedding.subtype _))).card := by
  let e := Function.Embedding.subtype (fun v : V ↦ v ∈ (S : Set V))
  have he : ((G.induce (S : Set V)).interedges A B).map (e.prodMap e) =
      G.interedges (A.map e) (B.map e) := by
    ext ⟨x, y⟩
    constructor
    · intro h
      obtain ⟨⟨a, b⟩, hab, hp⟩ := mem_map.mp h
      change (e a, e b) = (x, y) at hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      obtain ⟨ha, hb, hadj⟩ := ((G.induce _).mem_interedges_iff).mp hab
      exact G.mem_interedges_iff.mpr ⟨mem_map.mpr ⟨a, ha, rfl⟩, mem_map.mpr ⟨b, hb, rfl⟩, hadj⟩
    · intro h
      obtain ⟨hx, hy, hadj⟩ := G.mem_interedges_iff.mp h
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
      exact mem_map.mpr ⟨(a, b), (G.induce _).mem_interedges_iff.mpr ⟨ha, hb, hadj⟩, rfl⟩
  simpa only [card_map] using congrArg Finset.card he

/-- Restricting both sides of an ordered rectangle cannot increase its number of nonadjacent
pairs. Diagonal pairs count as nonadjacent when the sides overlap. -/
public theorem interedges_deficit_mono {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y A B : Finset V} (hx : X ⊆ A) (hy : Y ⊆ B) :
    X.card * Y.card - (G.interedges X Y).card ≤ A.card * B.card - (G.interedges A B).card := by
  have h₁ := Rel.card_interedges_add_card_interedges_compl G.Adj X Y
  have h₂ := Rel.card_interedges_add_card_interedges_compl G.Adj A B
  change (G.interedges X Y).card + _ = _ at h₁
  change (G.interedges A B).card + _ = _ at h₂
  have h := card_le_card (Rel.interedges_mono (r := fun x y ↦ ¬ G.Adj x y) hx hy)
  omega

end SimpleGraph
