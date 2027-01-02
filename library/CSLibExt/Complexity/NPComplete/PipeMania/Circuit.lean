/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.Contract
import CSLibExt.Complexity.NPComplete.PipeMania.Projection

/-!
# A route lifts into a single circuit

At a crossing both vertical sides are used, so consecutive steps of the route cannot turn
from one visit to the other. Thus a predicate that is constant on each switch circuit stays
constant along the route. Every wire is reached, forcing all the ports into one circuit.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open Switch

variable {c : List (List ℕ)} {s : Finset (Fin c.length)} {q : ℕ} {w : List (ℕ × ℕ)}

private theorem cross_location {u v : Visit c s} (hu : u.1.2 = false) (hv : v.1.2 = false)
    (a : Horizontal c u.1.1 u.2.val) (b : Vertical c v.1.1 v.2.val) (e : project u = project v) :
    ∃ (p : Port c) (y x : ℕ), project u = (16 + y, x) ∧ Leg c p x ∧
      0 < y ∧ y < altitude c p ∧ y ≤ ceiling c.length := by
  have h : address (c := c) u.1.1 ≠ (0, 0) := by
    unfold Horizontal at a
    rcases across_cases u.1.1 with ⟨_, he⟩ | ⟨hne, _⟩
    · omega
    · exact hne
  have h₁ := altitude_le h
  have h₂ := high_wire u.1.1
  have row : (project u).1 = 16 + altitude c u.1.1 := by
    simp only [project, point, hu, Bool.false_eq_true, ↓reduceIte, wirePoint, not_le.mpr a.1, a.2]
  have col : Leg c v.1.1 (project v).2 ∧ (project v).1 < 16 + altitude c v.1.1 := by
    have hd := across_cases v.1.1
    unfold Vertical at b
    simp only [project, point, hv, Bool.false_eq_true, ↓reduceIte, wirePoint, Leg]
    split_ifs <;> dsimp only <;> omega
  rw [e] at row
  exact ⟨v.1.1, altitude c u.1.1, (project v).2, e.trans (Prod.ext row rfl), col.1,
    by omega, by omega, h₁⟩

private theorem must_go_straight (hq : q ≤ c.length) (h : Route (board q c) w)
    {u v : Visit c s} (hne : u ≠ v) (e : project u = project v) {k : ℕ}
    (hk : 0 < k) (hn : k < target (board q c)) (he : tile (board q c) w k = project u) :
    Straight (tile (board q c) w (k - 1)) (tile (board q c) w k) (tile (board q c) w (k + 1)) := by
  obtain ⟨hu, hv, hor⟩ := project_cross hne e
  have hl : ∃ (p : Port c) (y x : ℕ), project u = (16 + y, x) ∧ Leg c p x ∧
      0 < y ∧ y < altitude c p ∧ y ≤ ceiling c.length := by
    rcases hor with ⟨a, b⟩ | ⟨a, b⟩
    · exact cross_location hu hv a b e
    · rw [e]
      exact cross_location hv hu b a e.symm
  obtain ⟨p, y, x, hy, hx, hpos, ha, hb⟩ := hl
  have h₁ := forced_through (y := y - 1) hq h hx (by omega) (by omega)
  have h₂ := forced_through hq h hx ha hb
  unfold vert at h₁ h₂
  rw [show 16 + (y - 1) + 1 = 16 + y by omega] at h₁
  exact h.straight_of_opposite hk hn (he.trans hy) h₁ h₂
    (fun eq => by have := congrArg Prod.fst eq; dsimp only at this; omega) (Or.inr ⟨rfl, rfl⟩)

private def color (P : Port c → Prop) (u : Visit c s) : Prop :=
  if u.1.2 then P u.1.1 else P (wire c u.1.1)

private theorem color_step (P : Port c → Prop)
    (hp : ∀ p, P (wire c (shift (c := c) s p)) ↔ P p) (u : Visit c s) :
    color P (advance u) ↔ color P u := by
  by_cases he : u.2.val + 1 < span c s u.1
  · have e : advance u = ⟨u.1, ⟨u.2.val + 1, he⟩⟩ := by simp only [advance, he, ↓reduceDIte]
    rw [e]; rfl
  · have e : advance u = ⟨follow c s u.1, ⟨0, span_pos _⟩⟩ := by
      simp only [advance, he, ↓reduceDIte]
    rw [e]
    cases h : u.1.2 <;> simp [color, follow, h, hp]

private theorem at_end {u : Visit c s} {x y : ℕ × ℕ} (he : edgeOf u = s(x, y))
    (P : Port c → Prop) (hp : ∀ p, P (wire c (shift (c := c) s p)) ↔ P p) :
    ∃ v : Visit c s, project v = y ∧ (color P v ↔ color P u) ∧
      (project (advance v) = x ∨ ∃ z, advance z = v ∧ project z = x) := by
  rcases Sym2.eq_iff.mp he with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨advance u, b, color_step P hp u, Or.inr ⟨u, rfl, a⟩⟩
  · exact ⟨u, a, Iff.rfl, Or.inl b⟩

private def stepEdge (q : ℕ) (c : List (List ℕ)) (w : List (ℕ × ℕ)) (k : ℕ) :=
  s(tile (board q c) w k, tile (board q c) w (k + 1))

private theorem color_next (hq : q ≤ c.length) (h : Route (board q c) w)
    (P : Port c → Prop) (hp : ∀ p, P (wire c (shift (c := c) s p)) ↔ P p)
    {i : ℕ} (hi : i + 1 < target (board q c)) {u v : Visit c s}
    (eu : edgeOf u = stepEdge q c w i) (ev : edgeOf v = stepEdge q c w (i + 1)) :
    color P u ↔ color P v := by
  unfold stepEdge at eu ev
  obtain ⟨a, ha, hca, ax⟩ := at_end eu P hp
  rw [Sym2.eq_swap (a := tile (board q c) w (i + 1))] at ev
  obtain ⟨b, hb, hcb, by'⟩ := at_end ev P hp
  have eq : a = b := by
    by_contra hne
    have e := ha.trans hb.symm
    have hs := must_go_straight hq h hne e (by omega) hi ha.symm
    have hd := not_straight_of_cross hne e ax by'
      (by rw [ha]; exact h.2.2.2.1 i (by omega)) (by rw [ha]; exact h.2.2.2.1 _ hi)
    rw [ha] at hd
    exact hd hs
  rw [eq] at hca
  exact hca.symm.trans hcb

private theorem color_between (hq : q ≤ c.length) (h : Route (board q c) w) (hl : Lifts q c w s)
    (P : Port c → Prop) (hp : ∀ p, P (wire c (shift (c := c) s p)) ↔ P p)
    {i j : ℕ} (hij : i < j) (hj : j < target (board q c)) {u v : Visit c s}
    (eu : edgeOf u = stepEdge q c w i) (ev : edgeOf v = stepEdge q c w j) :
    color P u ↔ color P v := by
  induction j generalizing v with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst i
      exact color_next hq h P hp hj eu ev
    obtain ⟨z, ez⟩ := hl _ (h.step_mem (show j < target (board q c) by omega))
    exact (ih (by omega) (by omega) ez).trans (color_next hq h P hp hj ez ev)

private def outputVisit (c : List (List ℕ)) (s : Finset (Fin c.length)) (p : Port c) : Visit c s :=
  ⟨(p, false), ⟨0, span_pos _⟩⟩

private theorem output_edge (p : Port c) :
    edgeOf (outputVisit c s p) = vert 16 (startCol c p) := by
  have h : 1 ≤ altitude c p := by have := high_wire p; omega
  rw [edgeOf, project_advance]
  simp [project, outputVisit, point, wirePoint, h, vert]

/-- For at least `q` triples, a lift of a route lies in one switch circuit. An invariant on the
inputs is constant along the route, which uses the first edge at every output. -/
public theorem Lifts.single (hq : q ≤ c.length) (h : Route (board q c) w) (hl : Lifts q c w s) :
    Single c s := by
  intro P hp a b
  obtain ⟨p, rfl⟩ := (wire_bijective c).2 a
  obtain ⟨r, rfl⟩ := (wire_bijective c).2 b
  have hit (d : Port c) : ∃ k < target (board q c),
      edgeOf (outputVisit c s d) = stepEdge q c w k := by
    have h₁ := forced_through (x := startCol c d) (p := d) (y := 0) hq h (Or.inl rfl)
      (by have := high_wire d; omega) (Nat.zero_le _)
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h₁
    rw [Finset.mem_range, h.1] at hk
    exact ⟨k, hk, (output_edge d).trans he.symm⟩
  obtain ⟨i, hi, ei⟩ := hit p
  obtain ⟨j, hj, ej⟩ := hit r
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact color_between hq h hl P hp lt hj ei ej
  · have e := ei.trans ej.symm
    rw [output_edge, output_edge, vert, vert, Sym2.eq_iff] at e
    by_cases he : p = r
    · rw [he]
    have := input_spacing _ _ he
    simp only [Prod.mk.injEq, startCol] at e
    omega
  · exact (color_between hq h hl P hp gt hi ej ei).symm

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
