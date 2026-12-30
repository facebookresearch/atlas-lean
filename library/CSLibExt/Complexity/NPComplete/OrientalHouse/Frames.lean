/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Overlay

/-!
# Placing the closed pieces on the white blocks

Use the same frames for the blocks and their sides. The images of the
pieces partition the white blocks of the occupied tiles. Every other
tile is entirely white.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Tile Block

variable (P : Plan) (bond : Point → Point → Prop)

/-- Embed a block in the drawing before opening the contact sides. -/
noncomputable def position : ∀ i : P.Chunk, (P.fragment i).White → (P.mat bond).White
  | .inl h, x => ⟨P.atBlock h x.val, (P.white_at x.property.1).mpr x.property⟩
  | .inr u, x => ⟨put (P.tileOf u) (P.form u).turn x.val, P.white_ext u x.property⟩

noncomputable def rotation : P.Chunk → Fin 4
  | .inl h => P.angle h
  | .inr u => (P.form u).turn

theorem position_inj (i) : Function.Injective (P.position bond i) := by
  intro x y e
  have a := congrArg Subtype.val e
  apply Subtype.ext
  cases i with
  | inl h => exact P.at_inj h a
  | inr u =>
    have eq := congrArg (fun p => localPoint p (P.form u).turn) a
    simpa only [position, local_put _ _ _ (P.sq u x.property),
      local_put _ _ _ (P.sq u y.property)] using eq

theorem position_apart {i j} (x : (P.fragment i).White) (y : (P.fragment j).White)
    (e : P.position bond i x = P.position bond j y) : i = j := by
  have eq := congrArg Subtype.val e
  rcases i with h | u <;> rcases j with k | v
  · exact congrArg Sum.inl (P.disjoint (h := h) (k := k) x.property.1 y.property.1 eq)
  · exact (P.excluded v y.property (a := h) x.property.1 eq.symm).elim
  · exact (P.excluded u x.property (a := k) y.property.1 eq).elim
  have a := congrArg index eq
  simp only [position, index_put _ _ _ (P.sq u x.property),
    index_put _ _ _ (P.sq v y.property)] at a
  exact congrArg Sum.inr (P.inject a)

/-- The family of closed placed fragments in the drawing. -/
noncomputable def parts : Fragments (P.mat bond).White P.Chunk :=
  ⟨P.fragment, P.position bond, P.rotation, P.position_inj bond, P.position_apart bond⟩

theorem active (b : (P.mat bond).White) :
    (P.parts bond).active b ↔ index b.val ∈ Set.range P.tileOf := by
  constructor
  · rintro ⟨h | u, x, rfl⟩
    · exact ⟨P.home h, (P.placed h x.property.1).2.1.symm⟩
    exact ⟨u, (index_put _ _ _ (P.sq u x.property)).symm⟩
  rintro ⟨u, hu⟩
  obtain ⟨sq, e⟩ := Tile.split b.val (P.form u).turn
  rw [← hu] at e
  rcases P.ext_or_core u sq with h | ⟨a, rfl, inside⟩
  · exact ⟨.inr u, ⟨_, h⟩, Subtype.ext e⟩
  have he : P.atBlock a (localPoint b.val (P.form (P.home a)).turn - (P.drawing.wheel a).origin) =
      b.val := by rw [P.rotate_add, add_sub_cancel]; exact e
  have w := (P.white_at inside).mp (he.symm ▸ (show P.white b.val from b.property))
  exact ⟨.inl a, ⟨_, w⟩, Subtype.ext he⟩

theorem forest (i) : (P.fragment i).seams.Forest := by
  rcases i with h | u
  · exact Core.core_forest (P.span_bounds h).1 (P.span_bounds h).2 _
  exact (ExteriorTransfer.closed (P.form u).shape (P.mode u)).1

theorem unfilled (p : Point) (hp : P.InGrid p) (off : index p ∉ Set.range P.tileOf) :
    P.white p := by
  refine ⟨hp, ?_⟩
  rintro ⟨a, k, rfl⟩
  have inside : Core.Inside (P.span a) (k.val, 0) := by unfold Core.Inside; omega
  exact off ⟨P.home a, (P.placed a inside).2.1.symm⟩

theorem rotated (i) (x : (P.fragment i).White) (d : Fin 4) (h : (P.fragment i).Used x d) :
    (P.position bond i ((P.fragment i).other x d h)).val =
      (P.position bond i x).val + delta (P.rotation i + d) := by
  rcases i with a | u
  · change P.atBlock a (x.val + delta d) = P.atBlock a x.val + delta (P.angle a + d)
    rw [P.rotate_add, P.rotate_add, ← add_assoc, Tile.step]
  exact Tile.step _ _ _ _

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan
