/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Join
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Placement
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Coloring

/-!
# The signed drawing for a formula array

Read the three constraint positions and the complemented wires of each
layer in its own local coordinates. The first west lead has a unary gate
and is inverted. The last east lead has a unary gate without inversion.
The vertical boundary leads are free. A predicate constant along every
segment is constant on every crossing and across each unit join.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Crossing Logic

variable (P : Plan)

/-- Location of the first input lane in a panel. -/
def base (i j : ℕ) := origin i j + (12, 32)

private theorem propagate (p : Point → Prop) (h : ∀ e : P.Edge, p e.val.a ↔ p e.val.b)
    (i j : ℕ) (hi : i < P.rows) (hj : j < P.cols) :
    (∀ r ∈ P.inside i j, p r.a ↔ p (base i j)) ∧
    (p (origin i j + (0, 544)) ↔ p (base i j)) ∧
    (p (origin i j + (127, 544)) ↔ p (base i j)) ∧
    (p (origin i j + (64, 0)) ↔ p (base i j)) ∧
    (p (origin i j + (64, 1087)) ↔ p (base i j)) := by
  let q (t : Point) := p (origin i j + t) ↔ p (base i j)
  have step : Tile.Run.Constant (panel (maskAt P.cols P.bits i j)) q := by
    intro r hr
    let e : P.Edge := ⟨r.shift (origin i j),
      .inl ⟨i, j, hi, hj, List.mem_map.mpr ⟨r, hr, rfl⟩⟩⟩
    exact iff_congr (h e) Iff.rfl
  obtain ⟨all, pins⟩ := Crossing.connected _ q step Iff.rfl
  refine ⟨?_, pins⟩
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  exact all s hs

/-- Connectivity holds independently of the literal masks and polarities. -/
theorem connected (p : Point → Prop) (h : ∀ e : P.Edge, p e.val.a ↔ p e.val.b) :
    ∀ e : P.Edge, p e.val.a → ∀ f : P.Edge, p f.val.a := by
  have cell := P.propagate p h
  have rows (i : ℕ) (hi : i < P.rows) : p (base i 0) ↔ p (base 0 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have lt : i < P.rows := by omega
      let e : P.Edge := ⟨south i 0, .inr ⟨i, 0, lt, P.width, .inr ⟨hi, rfl⟩⟩⟩
      exact (cell _ _ hi P.width).2.2.2.1.symm.trans ((h e).symm.trans
        ((cell _ _ lt P.width).2.2.2.2.trans (ih lt)))
  have patch (i j : ℕ) (hi : i < P.rows) (hj : j < P.cols) : p (base i j) ↔ p (base 0 0) := by
    induction j with
    | zero => exact rows i hi
    | succ j ih =>
      have lt : j < P.cols := by omega
      let e : P.Edge := ⟨east i j, .inr ⟨i, j, hi, lt, .inl ⟨hj, rfl⟩⟩⟩
      exact (cell _ _ hi hj).2.1.symm.trans ((h e).symm.trans
        ((cell _ _ hi lt).2.2.1.trans (ih lt)))
  have same (e : P.Edge) : p e.val.a ↔ p (base 0 0) := by
    rcases e.property with ⟨i, j, hi, hj, hr⟩ | ⟨i, j, hi, hj, he⟩
    · exact ((cell _ _ hi hj).1 _ hr).trans (patch _ _ hi hj)
    apply Iff.trans _ (patch _ _ hi hj)
    rcases he with ⟨-, eq⟩ | ⟨-, eq⟩ <;> rw [eq]
    · exact (cell _ _ hi hj).2.2.1
    · exact (cell _ _ hi hj).2.2.2.2
  exact fun e he f => (same f).mpr ((same e).mp he)

/-- Points of the three exact-one junctions on each active NAND layer. -/
def gates : List (ℕ × Option Op) → List Point
  | [] => []
  | (k, op) :: zs => (equations k op).map Prod.fst ++ (gates zs).map ((0, 32) + ·)

/-- Oriented pairs of endpoints with a change of sign. -/
def negatives : List (ℕ × Option Op) → List (Point × Point)
  | [] => []
  | (k, op) :: zs =>
      ((cables k op).filter fun c => c.src.2 ^^ c.dst.2).map (fun c => (c.edge.a, c.edge.b)) ++
      (negatives zs).map (fun t => ((0, 32) + t.1, (0, 32) + t.2))

/-- Global gate locations from the local program and the two horizontal caps. -/
def gate (p : Point) : Bool :=
  let z := owner p
  let q := p - origin z.1 z.2
  (z.2 == 0 && q == (0, 544)) || (z.2 + 1 == P.cols && q == (127, 544)) ||
    (gates (layers (maskAt P.cols P.bits z.1 z.2))).contains (q - (0, 32))

/-- Sign of the entire segment, before binary subdivision. -/
def invert (r : Tile.Run) : Bool :=
  let z := owner r.a
  let o := origin z.1 z.2
  let t := o + (0, 32)
  z == owner r.b && ((z.2 == 0 && r.a == o + (0, 544)) ||
    (negatives (layers (maskAt P.cols P.bits z.1 z.2))).contains (r.a - t, r.b - t))

/-- The actual connected drawing supplied to the rotation construction. -/
def drawing : Drawing P.Edge where
  run := Subtype.val
  gate := P.gate
  invert x := P.invert x.val
  axial := axial
  apart := apart
  spare := P.spare
  connected := P.connected

/-- No contact between distinct patches introduces an inversion. -/
theorem unsigned {r : Tile.Run} (h : P.Join r) : P.invert r = false := by
  simp [invert, different h]

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan
