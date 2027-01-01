/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Local

/-!
# The local subdivision of a wire

Ordinary segments use the signs from the patch. A joining segment has
two signal endpoints and positive sign, so its two halves never depend
on the literal in the adjacent patch. This determines the entire chain
of binary gates and signal switches from one set of flags.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Crossing Tile

/-- Local parameters of the binary subdivision. Segments reaching outside
the rectangle use a positive connection between signals. -/
noncomputable def Location.wire (l : Location) (r : Tile.Run) : Wire := by
  classical
  exact if r ∈ panel l.mask then ⟨l.gate r.a, l.gate r.b, l.invert r⟩
    else ⟨false, false, false⟩

namespace Plan

variable (P : Plan) {i j : ℕ}

private theorem inner (mask : Option Bool) (p : Point) (hp : p ∈ gates (layers mask)) :
    0 < p.1 ∧ p.1 < 127 ∧ 0 ≤ p.2 ∧ p.2 < 1024 := by
  have all : ∀ m : Option Bool, ∀ x ∈ gates (layers m),
      0 < x.1 ∧ x.1 < 127 ∧ 0 ≤ x.2 ∧ x.2 < 1024 := by
    rintro (_ | (_ | _)) <;> decide +kernel
  exact all mask p hp

private theorem caps (i j : ℕ) :
    P.gate (origin i j + (0, 544)) = decide (j = 0) ∧
    P.gate (origin i j + (127, 544)) = decide (j + 1 = P.cols) ∧
    P.gate (origin i j + (64, 0)) = false ∧ P.gate (origin i j + (64, 1087)) = false := by
  have outside (m : Option Bool) (p : Point) (h : p.1 = 0 ∨ p.1 = 127 ∨ p.2 = 0 ∨ p.2 = 1087) :
      (gates (layers m)).contains (p - (0, 32)) = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have a := inner m _ (List.contains_iff_mem.mp e)
    simp only [Prod.fst_sub, Prod.snd_sub] at a
    omega
  simp only [gate, address _ _ (p := (0, 544)) (by decide),
    address _ _ (p := (127, 544)) (by decide), address _ _ (p := (64, 0)) (by decide),
    address _ _ (p := (64, 1087)) (by decide), add_sub_cancel_left,
    outside _ (0, 544) (by decide), outside _ (127, 544) (by decide),
    outside _ (64, 0) (by decide), outside _ (64, 1087) (by decide)]
  refine ⟨Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_, ?_, ?_⟩ <;> simp

theorem join_kind {e : P.Edge} (h : P.Join e.val) :
    P.drawing.circuit.wire e = ⟨false, false, false⟩ := by
  change Wire.mk (P.gate e.val.a) (P.gate e.val.b) (P.invert e.val) = _
  rw [P.unsigned h]
  obtain ⟨i, j, -, -, ⟨hj, eq⟩ | ⟨-, eq⟩⟩ := h
  · rw [eq]
    simp only [east, (P.caps i j).2.1, (P.caps i (j + 1)).1]
    simp [ne_of_lt hj]
  rw [eq]
  simp only [south, (P.caps i j).2.2.2, (P.caps (i + 1) j).2.2.1]

/-- A run in a patch and its global translate describe the same oriented wire. -/
theorem wire_eq (hi : i < P.rows) (hj : j < P.cols) (e : P.Edge) (r : Tile.Run)
    (hr : r ∈ (P.flags i j).runs) (eq : e.val = r.shift (origin i j)) :
    P.drawing.circuit.wire e = (P.flags i j).wire r := by
  rw [Location.wire]
  split
  · next h =>
    obtain ⟨a, b, c⟩ := P.local_data i j r h
    change Wire.mk (P.gate e.val.a) (P.gate e.val.b) (P.invert e.val) = _
    rw [eq, a, b, c]
  next h => exact P.join_kind (by rw [eq]; exact (P.local_cases hi hj r hr).resolve_left h)

theorem node_shift (hi : i < P.rows) (hj : j < P.cols) (e : P.Edge) (r : Tile.Run)
    (hr : r ∈ (P.flags i j).runs) (eq : e.val = r.shift (origin i j)) (k : ℕ) :
    e.val.node (P.drawing.circuit.wire e) k = offset i j + r.node ((P.flags i j).wire r) k := by
  rw [P.wire_eq hi hj e r hr eq, eq, Tile.Run.node, pitch_shift, locate_shift]
  rfl

end Plan

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
