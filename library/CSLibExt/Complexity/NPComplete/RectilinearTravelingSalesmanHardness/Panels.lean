/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Passage
import Mathlib.Tactic.FinCases

/-!
# A family of constraint or signal tiles

A labeling numbers all arms of a family of tiles by a common type. The cyclic
order is transported from the occupied sides of each tile. In these coordinates
the global slot permutations are exactly the local ones.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Equiv Equiv.Perm

/-- A tile with its grid position, rotation and occupied sides. -/
structure Tile where
  /-- Grid position. -/
  cell : Cell
  /-- Clockwise quarter turns. -/
  rot : Fin 4
  /-- Shape before rotation. -/
  shape : Shape
  deriving DecidableEq

/-- All occupied sides of the given tiles. -/
abbrev Ports {X : Type*} (t : X → Tile) := Σ i, (t i).shape.Arm

/-- An indexed family of tiles of one kind, with distinct positions and
a bijection from their occupied sides to the global arm labels. -/
structure Panels (X A : Type*) where
  /-- Tile at each index. -/
  tile : X → Tile
  /-- Distinct tiles have distinct cells. -/
  unique : Function.Injective fun i => (tile i).cell
  /-- The global label of each arm. -/
  label : Ports tile ≃ A

namespace Panels

variable {X A : Type*} (p : Panels X A)

/-- Clockwise successor at the tile containing an arm. -/
def order : Perm A :=
  p.label.permCongr (Equiv.sigmaCongrRight fun i => finRotate (p.tile i).shape.arity)

/-- Cell at an arm. -/
def cell (a : A) := (p.tile (p.label.symm a).1).cell

/-- Outward direction at an arm. -/
def dir (a : A) : Fin 4 :=
  let v := p.label.symm a
  (p.tile v.1).shape.face (p.tile v.1).rot v.2

/-- Local slots at one tile embed in the global slots. -/
def slot (i : X) : (p.tile i).shape.Slot ↪ A × Fin 5 where
  toFun z := (p.label ⟨i, z.1⟩, z.2)
  inj' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq, p.label.injective.eq_iff, Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Prod.ext h.1.2 h.2

/-- Every global slot is at some tile. -/
theorem slot_surj (x : A × Fin 5) : ∃ i z, p.slot i z = x := by
  obtain ⟨a, k⟩ := x
  obtain ⟨⟨i, j⟩, rfl⟩ := p.label.surjective a
  exact ⟨i, (j, k), rfl⟩

/-- Clockwise order acts separately on each tile. -/
theorem order_label (i : X) (j : (p.tile i).shape.Arm) :
    p.order (p.label ⟨i, j⟩) = p.label ⟨i, finRotate _ j⟩ := by
  rw [order, permCongr_apply, p.label.symm_apply_apply]
  rfl

private theorem prev_label (i : X) (j : (p.tile i).shape.Arm) :
    p.order.symm (p.label ⟨i, j⟩) = p.label ⟨i, (finRotate _).symm j⟩ := by
  rw [Equiv.symm_apply_eq, order_label, Equiv.apply_symm_apply]

/-- The global constraint permutation agrees with the local gate on every slot. -/
theorem gate_slot [DecidableEq A] (i : X) (z : (p.tile i).shape.Slot) :
    gate p.order (p.slot i z) = p.slot i (gate (finRotate _) z) := by
  obtain ⟨j, k⟩ := z
  have hs (x : (p.tile i).shape.Slot) : p.slot i x = (p.label ⟨i, x.1⟩, x.2) := rfl
  fin_cases k <;> simp [gate, hs, order_label, prev_label] <;> split <;> rfl

/-- The global wheel permutation agrees with the local one on every slot. -/
theorem wheels_slot (i : X) (z : (p.tile i).shape.Slot) :
    wheels p.order (p.slot i z) = p.slot i (wheels (finRotate _) z) := by
  obtain ⟨j, k⟩ := z
  have hs (x : (p.tile i).shape.Slot) : p.slot i x = (p.label ⟨i, x.1⟩, x.2) := rfl
  fin_cases k <;> simp [wheels, hs, order_label, prev_label]

/-- A local constraint connection or a signal spoke of the indicated parity.
Odd spokes are traversed from the boundary toward the wheel. -/
def piece (x : A × Fin 5) (b : Option Bool) : Piece :=
  let v := p.label.symm x.1
  let t := p.tile v.1
  match b with
  | none => ⟨t.cell, t.rot, t.shape.bridge (v.2, x.2), false⟩
  | some d => ⟨t.cell, t.rot, t.shape.spoke (v.2, x.2) d, d⟩

/-- The connection at a local slot is the placed bridge, traversed forward. -/
theorem bridge_slot (i : X) (z : (p.tile i).shape.Slot) :
    p.piece (p.slot i z) none =
      ⟨(p.tile i).cell, (p.tile i).rot, (p.tile i).shape.bridge z, false⟩ := by
  change p.piece (p.label ⟨i, z.1⟩, z.2) none = _
  unfold piece
  rw [p.label.symm_apply_apply]

/-- The spoke at a local slot comes from the placed signal tile. -/
theorem spoke_slot (i : X) (z : (p.tile i).shape.Slot) (b : Bool) :
    p.piece (p.slot i z) (some b) =
      ⟨(p.tile i).cell, (p.tile i).rot, (p.tile i).shape.spoke z b, b⟩ := by
  change p.piece (p.label ⟨i, z.1⟩, z.2) (some b) = _
  unfold piece
  rw [p.label.symm_apply_apply]

/-- Boundary lane addressed by an arm and its clockwise lane number. -/
def boundary (x : A × Fin 5) (j : ℕ) : Diamond := lane (p.cell x.1) (p.dir x.1) j

private theorem at_slot (i : X) (z : (p.tile i).shape.Slot) (j : ℕ) :
    p.boundary (p.slot i z) j =
      place (p.tile i).cell (p.tile i).rot ((p.tile i).shape.port z.1 j) := by
  change p.boundary (p.label ⟨i, z.1⟩, z.2) j = _
  unfold boundary cell dir
  rw [p.label.symm_apply_apply, Shape.place_port]

/-- The entry lane of a constraint connection is odd. -/
theorem bridge_in (x : A × Fin 5) :
    (p.piece x none).tip false = p.boundary x (2 * x.2.val + 1) := by
  obtain ⟨i, z, rfl⟩ := p.slot_surj x
  rw [bridge_slot, at_slot]
  rfl

/-- The exit lane is even and belongs to the successor slot. -/
theorem bridge_out [DecidableEq A] (x : A × Fin 5) :
    (p.piece x none).tip true =
      p.boundary (gate p.order x) (2 * (gate p.order x).2.val) := by
  obtain ⟨i, z, rfl⟩ := p.slot_surj x
  rw [bridge_slot, gate_slot, at_slot]
  rfl

/-- The boundary end of a spoke uses the reversed pair number at the signal. -/
theorem spoke_out (x : A × Fin 5) (b : Bool) :
    (p.piece x (some b)).tip (!b) = p.boundary x (8 - 2 * x.2.val + b.toNat) := by
  obtain ⟨i, z, rfl⟩ := p.slot_surj x
  rw [spoke_slot, at_slot]
  cases b <;> rfl

/-- A step around a tile does not change cell. -/
theorem order_cell (a : A) : p.cell (p.order a) = p.cell a := by
  obtain ⟨⟨i, j⟩, rfl⟩ := p.label.surjective a
  simp [cell, order_label]

/-- A wheel step stays on the same tile. -/
theorem wheels_cell (x : A × Fin 5) :
    p.cell (wheels p.order x).1 = p.cell x.1 := by
  obtain ⟨i, z, rfl⟩ := p.slot_surj x
  rw [wheels_slot]
  have he (y : (p.tile i).shape.Slot) : p.cell (p.slot i y).1 = (p.tile i).cell := by
    change p.cell (p.label ⟨i, y.1⟩) = _
    simp [cell]
  rw [he, he]

/-- The cell of a piece is that of its arm. -/
theorem piece_cell (x : A × Fin 5) (b : Option Bool) : (p.piece x b).cell = p.cell x.1 := by
  cases b <;> rfl

/-- The wheel end of a spoke has strict clearance. -/
theorem spoke_in (x : A × Fin 5) (b : Bool) :
    Inside (p.cell x.1) ((p.piece x (some b)).tip b) := by
  rw [← piece_cell p x (some b)]
  obtain ⟨i, z, rfl⟩ := p.slot_surj x
  rw [spoke_slot]
  simp only [Piece.tip, ite_true]
  exact Shape.spoke_inside _ _ _ _ _

private theorem via_body (x y : Diamond) (l : List Cell) : (Route.via x l y).body ≠ [] := by
  cases l <;> simp [Route.via, Route.between]

/-- Every piece has a checked path, at least one interior run and fitting endpoints. -/
theorem valid (x : A × Fin 5) (b : Option Bool) : (p.piece x b).Valid := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, z, rfl⟩ := p.slot_surj x
    cases b with
    | none => rw [bridge_slot]; exact Shape.bridge_check _ _
    | some d => rw [spoke_slot]; exact (Shape.spoke_check _ _ _).1
  · obtain ⟨i, z, rfl⟩ := p.slot_surj x
    cases b with
    | none => rw [bridge_slot]; exact via_body _ _ _
    | some d => rw [spoke_slot]; exact via_body _ _ _
  · intro d
    rw [piece_cell]
    cases b with
    | some r =>
      by_cases h : d = r
      · subst d
        exact (p.spoke_in x r).fits
      rw [show d = !r by cases d <;> cases r <;> simp_all, spoke_out]
      exact lane_fits _ _ _ (by cases r <;> simp <;> omega)
    | none =>
      cases d
      · rw [bridge_in]
        exact lane_fits _ _ _ (by omega)
      · rw [bridge_out]
        have he : p.cell (gate p.order x).1 = p.cell x.1 := by
          obtain ⟨i, z, rfl⟩ := p.slot_surj x
          rw [gate_slot]
          change p.cell (p.label ⟨i, _⟩) = p.cell (p.label ⟨i, _⟩)
          simp [cell]
        rw [← he]
        exact lane_fits _ _ _ (by omega)

end Panels

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
