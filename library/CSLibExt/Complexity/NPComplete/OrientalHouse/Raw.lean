/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.LayerMap
public import CSLibExt.Complexity.NPComplete.OrientalHouse.GridSeams
public import CSLibExt.Complexity.NPComplete.OrientalHouse.RotatedInk

/-!
# Reading a property in a rotated fragment

A query on a core uses its width, cut bit, rotation, local block and
side. On an exterior it uses the shape and mode instead. The same query
in the local patch table and in the global drawing gives the same answer.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Tile Block ExteriorTransfer

abbrev CoreQuery := ℕ → Bool → Fin 4 → Point → Fin 4 → Prop
abbrev ExtQuery := Shape → Option Bool → Point → Fin 4 → Prop

/-- Test a property in any core rectangle containing this block. -/
def Location.coreAt (l : Location) (b : Point) (d : Fin 4) (F : CoreQuery) :=
  let v := index b
  ∃ T W p e, (l.Placed v T (some true) ∧ W ∈ wheels T.shape) ∧ Core.Inside W.width p ∧
    b = put v T.turn (W.origin + p) ∧ d = T.turn + e ∧
    F W.width (W.cut (l.north && l.west && decide (v = dilate (64, 0)))) T.turn p e

/-- Test a property on the white exterior of the selected template. -/
def Location.extAt (l : Location) (b : Point) (d : Fin 4) (F : ExtQuery) :=
  ∃ T s p e, l.Placed (index b) T s ∧ (piece T.shape s).white p ∧
    b = put (index b) T.turn p ∧ d = T.turn + e ∧ F T.shape s p e

namespace Plan

variable (P : Plan)

def coreAt (b : Point) (d : Fin 4) (F : CoreQuery) :=
  ∃ h p e, Core.Inside (P.span h) p ∧ b = P.atBlock h p ∧ d = P.angle h + e ∧
    F (P.span h) (P.slit h) (P.angle h) p e

def extAt (b : Point) (d : Fin 4) (F : ExtQuery) :=
  ∃ u p e, (P.exterior u).white p ∧ b = put (P.tileOf u) (P.form u).turn p ∧
    d = (P.form u).turn + e ∧ F (P.form u).shape (P.mode u) p e

variable {i j : ℕ} {b : Point} (hi : i < P.rows) (hj : j < P.cols) (hb : Within (index b))

include hi hj hb in
theorem read_core (d F) : (P.flags i j).coreAt b d F ↔ P.coreAt (move i j + b) d F := by
  constructor
  · rintro ⟨T, W, p, e, found, on, eq, rfl, yes⟩
    obtain ⟨h, atSite, rfl, rfl⟩ := (P.patch_wheel hi hj hb T W).mp found
    rw [P.drawing.width] at on yes
    refine ⟨h, p, e, on, ?_, rfl, ?_⟩
    · rw [P.rotate_add, atSite, put_move]
      exact congrArg (move i j + ·) eq
    rw [P.slit_iff hb h atSite]
    exact yes
  rintro ⟨h, p, e, on, eq, rfl, yes⟩
  have atSite := (P.placed h on).2.1.symm
  rw [← eq, index_move] at atSite
  refine ⟨_, _, p, e, (P.patch_wheel hi hj hb _ _).mpr ⟨h, atSite, rfl, rfl⟩, ?_, ?_, rfl, ?_⟩
  · rw [P.drawing.width]; exact on
  · rw [P.rotate_add, atSite, put_move] at eq
    exact add_left_cancel eq
  rw [P.drawing.width, ← P.slit_iff hb h atSite]
  exact yes

include hi hj hb in
theorem read_ext (d F) : (P.flags i j).extAt b d F ↔ P.extAt (move i j + b) d F := by
  constructor
  · rintro ⟨T, s, p, e, found, on, eq, rfl, yes⟩
    obtain ⟨u, atSite, rfl, rfl⟩ := (P.patch_face hi hj hb T s).mp found
    refine ⟨u, p, e, on, ?_, rfl, yes⟩
    rw [atSite, put_move]
    exact congrArg (move i j + ·) eq
  rintro ⟨u, p, e, on, eq, rfl, yes⟩
  have atSite := (index_put (P.tileOf u) p (P.form u).turn (P.sq u on)).symm
  rw [← eq, index_move] at atSite
  refine ⟨_, _, p, e, (P.patch_face hi hj hb _ _).mpr ⟨u, atSite, rfl, rfl⟩, on, ?_, rfl, yes⟩
  rw [atSite, put_move] at eq
  exact add_left_cancel eq

theorem core_white (x : P.Corner) (F : CoreQuery) : P.coreAt x.1.val x.2 F ↔
    ∃ h, ∃ y : (Core.sewing (P.span h) (P.slit h)).White × Fin 4,
      x = (P.parts emptyBond).corner (.inl h) y ∧
        F (P.span h) (P.slit h) (P.angle h) y.1.val y.2 := by
  constructor
  · rintro ⟨h, p, e, inside, eq, side, yes⟩
    have hw : P.white (P.atBlock h p) := eq ▸ x.1.property
    exact ⟨h, (⟨p, (P.white_at inside).mp hw⟩, e), Prod.ext (Subtype.ext eq) side, yes⟩
  rintro ⟨h, y, rfl, yes⟩
  exact ⟨h, y.1.val, y.2, y.1.property.1, rfl, rfl, yes⟩

theorem ext_white (x : P.Corner) (F : ExtQuery) : P.extAt x.1.val x.2 F ↔
    ∃ u, ∃ y : (P.exterior u).White × Fin 4, x = (P.parts emptyBond).corner (.inr u) y ∧
      F (P.form u).shape (P.mode u) y.1.val y.2 := by
  constructor
  · rintro ⟨u, p, e, inside, eq, side, yes⟩
    exact ⟨u, (⟨p, inside⟩, e), Prod.ext (Subtype.ext eq) side, yes⟩
  rintro ⟨u, y, rfl, yes⟩
  exact ⟨u, y.1.val, y.2, y.1.property, rfl, rfl, yes⟩

end Plan

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
