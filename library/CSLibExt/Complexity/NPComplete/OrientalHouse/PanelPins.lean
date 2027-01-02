/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Station

/-!
# The four pins of each signed crossing

At an internal boundary use the two ends of the same unit join. At an
outer boundary use an end of the corresponding lead. On the west cap
we read the value after inversion, not the true value at the unary gate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Tile Crossing

/-- Original segment and the end of it at which to read a lead. -/
def Location.pin (l : Location) : Side → Tile.Run × Bool
  | .west => if l.west then (⟨(0, 544), (4, 544)⟩, true) else (⟨(-1, 544), (0, 544)⟩, true)
  | .north => if l.north then (⟨(64, 0), (64, 8)⟩, false) else (⟨(64, -1), (64, 0)⟩, true)
  | .east => if l.east then (⟨(120, 544), (127, 544)⟩, true) else (⟨(127, 544), (128, 544)⟩, false)
  | .south => if l.south then (⟨(64, 1080), (64, 1087)⟩, true)
    else (⟨(64, 1087), (64, 1088)⟩, false)

theorem Location.pin_mem (l : Location) (s : Side) : (l.pin s).1 ∈ l.runs := by
  simp only [runs, List.mem_append, List.mem_ite_nil_left,
    Crossing.panel, leads, Tile.runs, List.mem_cons, List.not_mem_nil, or_false]
  cases s <;> rw [pin] <;> split <;> simp_all

namespace Plan

variable (P : Plan) {i j : ℕ}

/-- Out-of-range indices are immaterial to the partition. -/
def pin (i j : ℕ) (s : Side) : P.Edge × Bool :=
  if h : i < P.rows ∧ j < P.cols then
    let l := P.flags i j
    (⟨(l.pin s).1.shift (origin i j), P.local_edge h.1 h.2 _ (l.pin_mem s)⟩, (l.pin s).2)
  else (P.firstEdge, false)

theorem pin_eq (hi : i < P.rows) (hj : j < P.cols) (s : Side) :
    ((P.pin i j s).1.val, (P.pin i j s).2) =
      (((P.flags i j).pin s).1.shift (origin i j), ((P.flags i j).pin s).2) := by
  rw [pin, dite_eq_left ⟨hi, hj⟩]

theorem pin_owner (hi : i < P.rows) (hj : j < P.cols) (s : Side) :
    owner (P.drawing.point (P.pin i j s)) = (i, j) := by
  have eq := Prod.mk.inj (P.pin_eq hi hj s)
  change owner (if (P.pin i j s).2 then (P.pin i j s).1.val.b else (P.pin i j s).1.val.a) = _
  rw [eq.1, eq.2]
  cases s <;> simp only [Location.pin] <;> split_ifs <;>
    first | contradiction | apply address; decide

private theorem horizontal (hi : i < P.rows) (hj : j + 1 < P.cols) :
    P.pin i j .east = (⟨east i j, .inr ⟨i, j, hi, by omega, .inl ⟨hj, rfl⟩⟩⟩, false) ∧
    P.pin i (j + 1) .west = (⟨east i j, .inr ⟨i, j, hi, by omega, .inl ⟨hj, rfl⟩⟩⟩, true) := by
  have lt : j < P.cols := by omega
  have e := Prod.mk.inj (P.pin_eq hi lt .east)
  have w := Prod.mk.inj (P.pin_eq hi hj .west)
  refine ⟨Prod.ext (Subtype.ext ?_) ?_, Prod.ext (Subtype.ext ?_) ?_⟩ <;>
    simp only [e.1, e.2, w.1, w.2] <;>
    simp [flags, locatePatch, Location.pin, ne_of_lt hj, Tile.Run.shift, east, origin,
      Prod.ext_iff] <;> omega

private theorem vertical (hi : i + 1 < P.rows) (hj : j < P.cols) :
    P.pin i j .south = (⟨south i j, .inr ⟨i, j, by omega, hj, .inr ⟨hi, rfl⟩⟩⟩, false) ∧
    P.pin (i + 1) j .north = (⟨south i j, .inr ⟨i, j, by omega, hj, .inr ⟨hi, rfl⟩⟩⟩, true) := by
  have lt : i < P.rows := by omega
  simp [pin, hi, hj, lt, flags, locatePatch, Location.pin, ne_of_lt hi, Subtype.ext_iff,
    Tile.Run.shift, south, origin, Prod.ext_iff]
  omega

/-- Splitting the signed circuit by endpoint address cuts precisely the positive unit joins. -/
def patches : P.drawing.circuit.Patches P.rows P.cols where
  owner x := owner (P.drawing.point x)
  pin := P.pin
  bound := by
    rintro ⟨e, _ | _⟩
    · exact vertex e (.inl rfl)
    · exact vertex e (.inr rfl)
  localRot x := congrArg owner (P.drawing.geometry x).1
  localPin _ _ := P.pin_owner
  join := by
    rintro x y ⟨i, j, hi, hj, ⟨lt, rfl, rfl⟩ | ⟨lt, rfl, rfl⟩⟩
    · rw [(P.horizontal hi lt).1, (P.horizontal hi lt).2]
      exact ⟨rfl, P.unsigned ⟨i, j, hi, hj, .inl ⟨lt, rfl⟩⟩⟩
    · rw [(P.vertical lt hj).1, (P.vertical lt hj).2]
      exact ⟨rfl, P.unsigned ⟨i, j, hi, hj, .inr ⟨lt, rfl⟩⟩⟩
  split := by
    rintro ⟨⟨r, hr⟩, b⟩ ne
    rcases (show P.Local r ∨ P.Join r from hr) with ⟨i, j, _, _, h⟩ | ⟨i, j, hi, hj, h⟩
    · have eq : owner r.a = owner r.b := (belongs h (Tile.Run.end_mem (.inl rfl))).trans
        (belongs h (Tile.Run.end_mem (.inr rfl))).symm
      exfalso
      apply ne
      cases b
      · exact eq.symm
      · exact eq
    have link : Signed.Link P.pin P.rows P.cols (⟨r, .inr ⟨i, j, hi, hj, h⟩⟩, false)
        (⟨r, .inr ⟨i, j, hi, hj, h⟩⟩, true) := by
      refine ⟨i, j, hi, hj, ?_⟩
      rcases h with ⟨lt, rfl⟩ | ⟨lt, rfl⟩
      · exact .inl ⟨lt, (P.horizontal hi lt).1.symm, (P.horizontal hi lt).2.symm⟩
      · exact .inr ⟨lt, (P.vertical lt hj).1.symm, (P.vertical lt hj).2.symm⟩
    cases b
    · exact .inl link
    · exact .inr link

end Plan

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
