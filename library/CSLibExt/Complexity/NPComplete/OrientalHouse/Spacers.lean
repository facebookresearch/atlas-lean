/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Shift

/-!
# Tile addresses for ports and straight spacers

Each port lies at a subdivision node and faces along its segment. Each
spacer lies strictly inside a link. Test for these two kinds of occupancy
using only local runs and the parameters of their binary subdivisions.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

namespace Tile.Run

/-- Direction out of the indicated end, viewed along its own link. -/
def direction (r : Run) (b : Bool) := if b then heading r.b r.a else heading r.a r.b

/-- The interior tile at offset `k` belongs to a particular link. -/
def Gap (r : Run) (w : Wire) (j k : ℕ) :=
  j < w.count ∧ w.pos r.pitch j < k ∧ k < w.pos r.pitch (j + 1)

theorem no_node {r : Run} {w : Wire} {j k : ℕ} (hr : r.axial) (gap : r.Gap w j k)
    (t : ℕ) (ht : t ≤ w.count) : r.node w t ≠ r.locate k := by
  obtain ⟨hj, low, high⟩ := gap
  have step := (w.positions (long hr)).2.2
  have inc (a b : ℕ) (le : a ≤ b) (hb : b ≤ w.count) : w.pos r.pitch a ≤ w.pos r.pitch b := by
    induction b, le using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (ih (by omega)).trans (step b hb).le
  intro he
  have eq : w.pos r.pitch t = k := r.locate_inj he
  rcases le_or_gt t j with a | a
  · exact (ne_of_lt ((inc _ _ a hj.le).trans_lt low)) eq
  exact (ne_of_gt (high.trans_le (inc _ _ a ht))) eq

end Tile.Run

namespace Location

/-- Detect the kind and direction of an incident port. -/
def Arm (l : Location) (p : Point) (gate : Bool) (d : Fin 4) :=
  ∃ r ∈ l.runs, ∃ j b, j < (l.wire r).count ∧
    r.node (l.wire r) (j + Bool.toNat b) = p ∧ (l.wire r).gate (j + b.toNat) = gate ∧
    r.direction b = d.val

/-- A straight spacer tile, with its orientation. -/
def Spacer (l : Location) (p : Point) (vertical : Bool) :=
  ∃ r ∈ l.runs, ∃ j k, r.Gap (l.wire r) j k ∧ r.locate k = p ∧ (r.a.1 == r.b.1) = vertical

end Location

namespace Plan

variable (P : Plan) {i j : ℕ} {p : Point}

/-- Tile bounds in the patch frame. -/
def Within (p : Point) := 0 ≤ p.1 ∧ p.1 < 1536 ∧ 0 ≤ p.2 ∧ p.2 < 13056

/-- The global spacer at a specified offset of a particular link. -/
def GapAt (p : Point) (e : P.Edge) (j k : ℕ) :=
  e.val.Gap (P.drawing.circuit.wire e) j k ∧ e.val.locate k = p

private theorem gap_bounds {e : P.Edge} {j k : ℕ} (h : P.GapAt p e j k) :
    0 < k ∧ k < e.val.pitch := by
  exact ⟨(Nat.zero_le _).trans_lt h.1.2.1,
    h.1.2.2.trans_le (P.drawing.bounds e j h.1.1).2⟩

theorem gap_unique {e f : P.Edge} {a b k t : ℕ} (h : P.GapAt p e a k) (g : P.GapAt p f b t) :
    e = f ∧ a = b ∧ k = t := by
  obtain ⟨low, high⟩ := P.gap_bounds h
  obtain ⟨rfl, rfl⟩ := P.drawing.interior (e := e) (f := f) low high (P.gap_bounds g).2.le
    (h.2.trans g.2.symm)
  have one := Tile.Run.link_unique (axial e) (P.drawing.circuit.wire e) high
  have he : (⟨a, h.1.1⟩ : Fin (P.drawing.circuit.wire e).count) = ⟨b, g.1.1⟩ :=
    one.unique ⟨h.1.2.1.le, h.1.2.2⟩ ⟨g.1.2.1.le, g.1.2.2⟩
  exact ⟨rfl, congrArg Fin.val he, rfl⟩

theorem gap_free {e : P.Edge} {a k : ℕ} (h : P.GapAt p e a k) (x : P.drawing.circuit.Port) :
    P.drawing.site x ≠ p := by
  obtain ⟨⟨f, ⟨j, hj⟩⟩, b⟩ := x
  intro he
  have bounds := P.drawing.bounds f j hj
  have le : (P.drawing.circuit.wire f).pos f.val.pitch (j + b.toNat) ≤ f.val.pitch := by
    cases b
    · exact bounds.1.le.trans bounds.2
    · exact bounds.2
  obtain ⟨lo, hi⟩ := P.gap_bounds h
  have eq := (P.drawing.interior (e := e) (f := f) lo hi le (h.2.trans he.symm)).1
  subst f
  exact Tile.Run.no_node (axial e) h.1 (j + b.toNat) (by cases b <;> simp <;> omega)
    (he.trans h.2.symm)

/-- All port information needed to choose a switch or gate template is local. -/
theorem arm_iff (hi : i < P.rows) (hj : j < P.cols) (hp : Within p) (g : Bool) (d : Fin 4) :
    (P.flags i j).Arm p g d ↔ ∃ x : P.drawing.circuit.Port,
      P.drawing.site x = offset i j + p ∧ P.drawing.circuit.kind x = g ∧
        P.drawing.facing x = d := by
  have dir (e : P.Edge) (r : Tile.Run) (eq : e.val = r.shift (origin i j)) (b : Bool) :
      (P.drawing.side (e, b)).val = r.direction b := by
    change Tile.heading (if b then e.val.b else e.val.a)
      (if !b then e.val.b else e.val.a) = _
    cases b <;> simp [eq, Tile.Run.direction, Tile.Run.shift, Tile.heading]
  constructor
  · rintro ⟨r, hr, a, b, ha, pos, kind, face⟩
    let e : P.Edge := ⟨r.shift (origin i j), P.local_edge hi hj r hr⟩
    have hw := P.wire_eq hi hj e r hr rfl
    refine ⟨(⟨e, ⟨a, by rwa [hw]⟩⟩, b), ?_, ?_, Fin.ext ((dir e r rfl b).trans face)⟩
    · exact (P.node_shift hi hj e r hr rfl (a + b.toNat)).trans (congrArg (offset i j + ·) pos)
    · change (P.drawing.circuit.wire e).gate (a + b.toNat) = _
      rwa [hw]
  rintro ⟨⟨⟨e, ⟨a, ha⟩⟩, b⟩, pos, kind, rfl⟩
  have m := P.drawing.bounds e a ha
  have le : (P.drawing.circuit.wire e).pos e.val.pitch (a + b.toNat) ≤ e.val.pitch := by
    cases b
    · exact m.1.le.trans m.2
    · exact m.2
  have hit := Tile.Run.inside (axial e) le
  change e.val.node (P.drawing.circuit.wire e) (a + b.toNat) = _ at pos
  obtain ⟨r, hr, eq⟩ := P.global_edge i j e p hp (pos ▸ hit)
  have hw := P.wire_eq hi hj e r hr eq
  refine ⟨r, hr, a, b, by rwa [← hw], ?_, ?_, (dir e r eq b).symm⟩
  · rw [P.node_shift hi hj e r hr eq] at pos
    exact add_left_cancel pos
  · rw [← hw]; exact kind

/-- Straight spacers can also be selected without any information from the neighboring patch. -/
theorem spacer_iff (hi : i < P.rows) (hj : j < P.cols) (hp : Within p) (v : Bool) :
    (P.flags i j).Spacer p v ↔ ∃ e : P.Edge, ∃ a k,
      P.GapAt (offset i j + p) e a k ∧ (e.val.a.1 == e.val.b.1) = v := by
  have transfer (e : P.Edge) (r : Tile.Run) (hr : r ∈ (P.flags i j).runs)
      (eq : e.val = r.shift (origin i j)) (a k : ℕ) :
      (P.GapAt (offset i j + p) e a k ∧ (e.val.a.1 == e.val.b.1) = v) ↔
        r.Gap ((P.flags i j).wire r) a k ∧ r.locate k = p ∧ (r.a.1 == r.b.1) = v := by
    have vert : (e.val.a.1 == e.val.b.1) = (r.a.1 == r.b.1) := by
      apply Bool.eq_iff_iff.mpr
      simp [eq, Tile.Run.shift]
    rw [vert, GapAt, P.wire_eq hi hj e r hr eq, eq]
    simp only [Tile.Run.Gap, pitch_shift, locate_shift, add_right_inj, and_assoc]
  constructor
  · rintro ⟨r, hr, a, k, h⟩
    let e : P.Edge := ⟨r.shift (origin i j), P.local_edge hi hj r hr⟩
    exact ⟨e, a, k, (transfer e r hr rfl a k).mpr h⟩
  rintro ⟨e, a, k, h, vert⟩
  obtain ⟨r, hr, eq⟩ := P.global_edge i j e p hp
    (h.2 ▸ Tile.Run.inside (axial e) (P.gap_bounds h).2.le)
  exact ⟨r, hr, a, k, (transfer e r hr eq a k).mp ⟨h, vert⟩⟩

end Plan

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
