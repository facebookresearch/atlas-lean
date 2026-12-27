/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.LocalRule

/-!
# Removing the ambient graph from a patch constraint

On a signal vertex choose the diagonal color to be the value on any of
its ends. This choice also colors the exposed end of a boundary link,
without imposing a condition on the value in the neighboring patch.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Tile

variable (P : Plan) [DecidableEq P.Edge] {i j : ℕ} {v : P.Edge × Bool → Bool}
  {a : Point → Point → Bool}

private theorem incident (good : P.patches.Valid i j v) (x : P.Edge × Bool)
    (hx : P.patches.owner x = (i, j)) : P.drawing.AtPoint v (P.drawing.point x) := by
  refine (P.drawing.point_iff v x).mpr fun y he => (good y ?_).1
  exact (congrArg owner he).trans hx

/-- Choose the common value at each signal. At a gate use the directed
pair of endpoints. -/
theorem coloring (hi : i < P.rows) (hj : j < P.cols) (good : P.patches.Valid i j v) :
    ∃ a, Colored (P.inside i j) P.gate P.invert a ∧
      ∀ x, P.patches.owner x = (i, j) → P.endValue a x = v x := by
  classical
  obtain ⟨f, hf⟩ := P.drawing.encode v
  let diag (p : Point) := decide (∃ x, P.drawing.point x = p ∧ v x = true)
  let a (p q : Point) := if P.gate p then f p q else diag p
  have read (x) (hx : P.patches.owner x = (i, j)) :
      a (P.drawing.point x) (P.drawing.tip x) = v x := by
    unfold a
    cases g : P.gate (P.drawing.point x)
    · have rule := P.incident good x hx
      rw [Drawing.AtPoint, show P.drawing.gate (P.drawing.point x) = false from g,
        ite_eq_right (by decide)] at rule
      change diag (P.drawing.point x) = v x
      unfold diag
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨fun ⟨y, he, on⟩ => (rule _ _ rfl he).trans on, fun h => ⟨x, rfl, h⟩⟩
    · exact hf x
  refine ⟨a, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    let e : P.Edge := ⟨r, .inl ⟨i, j, hi, hj, hr⟩⟩
    have left : P.patches.owner (e, false) = (i, j) := belongs hr (Tile.Run.end_mem (.inl rfl))
    have right : P.patches.owner (e, true) = (i, j) := belongs hr (Tile.Run.end_mem (.inr rfl))
    have l := read (e, false) left
    have t := read (e, true) right
    change a r.a r.b = v (e, false) at l
    change a r.b r.a = v (e, true) at t
    rw [l, t]
    exact (good (e, false) left).2 right
  · intro p q _ hg
    simp [a, hg]
  · intro p q hd hg
    obtain ⟨x, rfl, rfl, hx⟩ := P.port_of_dart hi hj hd
    have rule := P.incident good x hx
    have gate : P.drawing.gate (P.drawing.point x) = true := hg
    rw [Drawing.AtPoint, ite_eq_left gate] at rule
    apply (P.gate_iff (p := P.drawing.point x) hi hj hx hg v a ?_).mp rule
    intro y he
    rw [← he]
    exact (read y ((congrArg owner he).trans hx)).symm
  intro x hx
  rw [← read _ hx]
  cases g : P.gate (P.drawing.point x) <;> simp [endValue, a, g]

/-- Conversely, a geometric coloring induces a valid partial valuation. -/
theorem valuation (hi : i < P.rows) (hj : j < P.cols)
    (good : Colored (P.inside i j) P.gate P.invert a) :
    P.patches.Valid i j (P.endValue a) := by
  intro x hx
  constructor
  · suffices P.drawing.AtPoint (P.endValue a) (P.drawing.point x) from
      (P.drawing.point_iff _ _).mp this _ rfl
    rw [Drawing.AtPoint]
    change (if P.gate (P.drawing.point x) then _ else _)
    split
    · next g =>
      apply (P.gate_iff hi hj hx g (P.endValue a) a ?_).mpr
      · exact good.test _ _ (P.dart_of_gate x hx g) g
      intro y hy
      simp [endValue, hy, g]
    next g =>
      intro y z hy hz
      simp [endValue, hy, hz, g]
  intro hy
  have hr := P.internal x hx hy
  obtain ⟨e, b⟩ := x
  have read (p q) (hd : (p, q) ∈ darts (P.inside i j)) :
      (if P.gate p then a p q else a p p) = a p q := by
    cases h : P.gate p
    · exact (good.signal p q hd h).symm
    · rfl
  have l : P.endValue a (e, false) = a e.val.a e.val.b := read _ _
    (dart_iff.mpr ⟨e.val, hr, .inl ⟨rfl, rfl⟩⟩)
  have r : P.endValue a (e, true) = a e.val.b e.val.a := read _ _
    (dart_iff.mpr ⟨e.val, hr, .inr ⟨rfl, rfl⟩⟩)
  have link : P.endValue a (e, true) = (P.endValue a (e, false) ^^ P.drawing.circuit.inv e) := by
    rw [l, r]; exact good.along _ hr
  cases b
  · exact link
  · change P.endValue a (e, false) = (P.endValue a (e, true) ^^ P.drawing.circuit.inv e)
    rw [link, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- The four visible values can be read from the list of internal runs. -/
theorem allows_iff (hi : i < P.rows) (hj : j < P.cols) (w u e b : Bool) :
    P.patches.Allows i j w u e b ↔ ∃ a, Colored (P.inside i j) P.gate P.invert a ∧
      P.patches.Leads i j (P.endValue a) w u e b := by
  constructor
  · rintro ⟨v, good, leads⟩
    obtain ⟨a, h, he⟩ := P.coloring hi hj good
    refine ⟨a, h, ?_⟩
    unfold Signed.Patches.Leads
    simp only [fun s => he _ (P.patches.localPin i j hi hj s)]
    exact leads
  rintro ⟨a, h, leads⟩
  exact ⟨_, P.valuation hi hj h, leads⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan
