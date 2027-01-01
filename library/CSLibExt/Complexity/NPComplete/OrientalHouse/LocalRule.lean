/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Endpoints
public import CSLibExt.Complexity.NPComplete.OrientalHouse.PanelPins

/-!
# The restriction of a valuation to a single crossing

Keep the color of a directed end at its ordered pair of points. Use the
diagonal entry at an ordinary vertex as the common value of its incidences.
A gate requires one true end. The two endpoint tests on a segment are
independent of its orientation, but its inversion bit is always read in the
original orientation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

namespace Tile

/-- A geometric coloring of a list of signed segments. -/
structure Colored (rs : List Run) (gate : Point → Bool) (inv : Run → Bool)
    (v : Point → Point → Bool) : Prop where
  along (r) : r ∈ rs → v r.b r.a = (v r.a r.b ^^ inv r)
  signal (p q) : (p, q) ∈ darts rs → gate p = false → v p q = v p p
  test (p q) : (p, q) ∈ darts rs → gate p = true → ∃! z, (p, z) ∈ darts rs ∧ v p z = true

theorem dart_iff {rs : List Run} {p q : Point} : (p, q) ∈ darts rs ↔
    ∃ r ∈ rs, (p = r.a ∧ q = r.b) ∨ (p = r.b ∧ q = r.a) := by
  simp only [darts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]

end Tile

namespace Plan

open Tile

variable (P : Plan) {i j : ℕ} {p q : Point}

/-- The value used at one end. Across an open boundary take the common
value of the ordinary vertex of the local drawing. -/
def endValue (v : Point → Point → Bool) (x : P.Edge × Bool) :=
  let p := P.drawing.point x
  let q := P.drawing.tip x
  if P.gate p then v p q else v p p

/-- Every directed internal run identifies an actual port in the panel. -/
theorem port_of_dart (hi : i < P.rows) (hj : j < P.cols) (h : (p, q) ∈ darts (P.inside i j)) :
    ∃ x, P.drawing.point x = p ∧ P.drawing.tip x = q ∧ P.patches.owner x = (i, j) := by
  obtain ⟨r, hr, pair⟩ := dart_iff.mp h
  let e : P.Edge := ⟨r, .inl ⟨i, j, hi, hj, hr⟩⟩
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(e, false), rfl, rfl, belongs hr (Tile.Run.end_mem (.inl rfl))⟩
  · exact ⟨(e, true), rfl, rfl, belongs hr (Tile.Run.end_mem (.inr rfl))⟩

/-- A gate cannot have a port on an external join. -/
theorem dart_of_gate (x : P.Edge × Bool) (hx : P.patches.owner x = (i, j))
    (hg : P.gate (P.drawing.point x)) :
    (P.drawing.point x, P.drawing.tip x) ∈ darts (P.inside i j) := by
  obtain ⟨e, b⟩ := x
  rcases e.property with ⟨a, k, -, -, hr⟩ | join
  · have hp : e.val.End (P.drawing.point (e, b)) := by
      cases b
      · exact .inl rfl
      · exact .inr rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((belongs hr (Tile.Run.end_mem hp)).symm.trans hx)
    apply dart_iff.mpr
    refine ⟨_, hr, ?_⟩
    cases b
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  have eq := P.join_kind join
  have off : P.gate (P.drawing.point (e, b)) = false := by
    cases b
    · exact congrArg Wire.left eq
    · exact congrArg Wire.right eq
  rw [off] at hg
  contradiction

/-- Every edge whose two ends have the same owner is internal. -/
theorem internal (x : P.Edge × Bool) (hx : P.patches.owner x = (i, j))
    (hy : P.patches.owner (Signed.other x) = (i, j)) : x.1.val ∈ P.inside i j := by
  obtain ⟨e, b⟩ := x
  rcases e.property with ⟨a, k, -, -, hr⟩ | join
  · have hp : e.val.End (P.drawing.point (e, b)) := by
      cases b
      · exact .inl rfl
      · exact .inr rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((belongs hr (Tile.Run.end_mem hp)).symm.trans hx)
    exact hr
  exfalso
  apply different join
  cases b
  · exact hx.trans hy.symm
  · exact hy.trans hx.symm

/-- The exact-one condition transfers along the bijection between incident
ports and geometric neighbors, including unary boundary constraints. -/
theorem gate_iff (hi : i < P.rows) (hj : j < P.cols) (hp : owner p = (i, j)) (hg : P.gate p)
    (v : P.Edge × Bool → Bool) (a : Point → Point → Bool)
    (read : ∀ x, P.drawing.point x = p → v x = a p (P.drawing.tip x)) :
    (∃! x, P.drawing.point x = p ∧ v x = true) ↔
      ∃! q, (p, q) ∈ darts (P.inside i j) ∧ a p q = true := by
  have dart (x) (hx : P.drawing.point x = p) : (p, P.drawing.tip x) ∈ darts (P.inside i j) := by
    have own : P.patches.owner x = (i, j) := (congrArg owner hx).trans hp
    rw [← hx]
    exact P.dart_of_gate x own (hx.symm ▸ hg)
  constructor
  · rintro ⟨x, ⟨hx, on⟩, only⟩
    refine ⟨_, ⟨dart x hx, (read x hx).symm.trans on⟩, ?_⟩
    rintro q ⟨h, yes⟩
    obtain ⟨y, hy, rfl, -⟩ := P.port_of_dart hi hj h
    exact congrArg P.drawing.tip (only y ⟨hy, (read y hy).trans yes⟩)
  rintro ⟨q, ⟨h, on⟩, only⟩
  obtain ⟨x, hx, rfl, -⟩ := P.port_of_dart hi hj h
  refine ⟨x, ⟨hx, (read x hx).trans on⟩, ?_⟩
  rintro y ⟨hy, yes⟩
  exact P.drawing.key_inj (hy.trans hx.symm) (only _ ⟨dart _ hy, (read _ hy).symm.trans yes⟩)

end Plan

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
