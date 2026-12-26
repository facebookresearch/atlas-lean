/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Active
import Mathlib.Data.List.Range
import Mathlib.Tactic.FinCases

/-!
# Three planar NOR circuits

Each circuit has two input slots and 34 later slots. The complement
of each incoming signal is stored at its input. The south output
copies the column bit, and the east output accumulates the disjunction
for the row. Four more slots are reserved for boundary attachments.

The tables give integer points, arcs and the sets of true slots for
the four input combinations. Finite checks validate the equations
and degree budgets here. The drawing module checks the geometry.
Since all circuit arcs go to earlier slots, fixed input bits
determine the internal values uniquely.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded

open Kernel

namespace Tile

/-- Integer coordinates relative to the center of a grid cell. -/
abbrev Site := ℤ × ℤ

/-- Slot coordinates for the cell with no literal. -/
def points0 : List Site :=
  [(0, -2424000), (-2424000, 0), (5, -1939187), (-1939190, 16), (-201983, -1656381),
    (-323174, -1454378), (-1656363, -201975), (-1454391, -323172), (-929176, -929169),
    (-888800, -888766), (-848381, -848363), (-444360, -1090760), (-1090778, -444400),
    (-484794, -484797), (-339327, -339354), (-193899, -193911), (-1632149, 185852),
    (-1397837, 379775), (-323162, 40418), (-379726, 266661), (-977648, 113144),
    (-888768, 323227), (-799886, 533310), (-913002, 985793), (-331277, 921156), (0, 2424000),
    (185861, -1632118), (379793, -1397838), (40406, -323195), (266662, -379752),
    (113160, -977669), (323219, -888786), (533280, -799903), (985784, -913020),
    (921129, -331257), (2424000, 0), (149, -2423890), (2423953, 190), (2423964, 230),
    (2423911, 193)]

/-- Circuit arcs for the cell with no literal. -/
def arcs0 : List Arc :=
  [(2, 0), (3, 1), (4, 2), (5, 4), (6, 3), (7, 6), (8, 5), (8, 7), (9, 8), (10, 9), (11, 5),
    (11, 10), (12, 7), (12, 10), (13, 11), (13, 12), (14, 13), (15, 14), (16, 3), (17, 16),
    (18, 15), (19, 18), (20, 17), (20, 19), (21, 20), (22, 21), (23, 17), (23, 22), (24, 19),
    (24, 22), (25, 23), (25, 24), (26, 2), (27, 26), (28, 15), (29, 28), (30, 27), (30, 29),
    (31, 30), (32, 31), (33, 27), (33, 32), (34, 29), (34, 32), (35, 33), (35, 34)]

/-- Slots with a true bit for each pair of input signals for the cell with no literal. -/
def values0 (x y : Bool) : List ℕ :=
  match x, y with
  | false, false =>
    [0, 1, 4, 6, 8, 10, 13, 15, 16, 19, 21, 23, 26, 29, 31, 33]
  | false, true =>
    [0, 3, 4, 7, 9, 11, 14, 17, 18, 21, 24, 26, 28, 30, 32, 35]
  | true, false =>
    [1, 2, 5, 6, 9, 12, 14, 16, 18, 20, 22, 25, 27, 28, 31, 34]
  | true, true =>
    [2, 3, 5, 7, 9, 13, 15, 17, 19, 21, 25, 27, 29, 31, 35]

/-- Slot coordinates for the cell with a positive literal. -/
def points1 : List Site :=
  [(0, -2424000), (-2424000, 0), (5, -1939187), (-1939190, 16), (-201983, -1656381),
    (-323174, -1454378), (-1656363, -201975), (-1454391, -323172), (-929176, -929169),
    (-888800, -888766), (-848381, -848363), (-444360, -1090760), (-1090778, -444400),
    (-484794, -484797), (-339327, -339354), (-193899, -193911), (-1632149, 185852),
    (-1397837, 379775), (-323162, 40418), (-379726, 266661), (-977648, 113144),
    (-888768, 323227), (-799886, 533310), (-913002, 985793), (-331277, 921156), (0, 2424000),
    (484821, -363558), (1163553, -533278), (-2403794, -2359860), (-2403778, -2360463),
    (-2403760, -2360359), (-2403781, -2360255), (-2403800, -2360151), (-2403776, -2360047),
    (-2403791, -2359943), (2424000, 0), (149, -2423890), (2423953, 190), (2423964, 230),
    (2423911, 193)]

/-- Circuit arcs for the cell with a positive literal. -/
def arcs1 : List Arc :=
  [(2, 0), (3, 1), (4, 2), (5, 4), (6, 3), (7, 6), (8, 5), (8, 7), (9, 8), (10, 9), (11, 5),
    (11, 10), (12, 7), (12, 10), (13, 11), (13, 12), (14, 13), (15, 14), (16, 3), (17, 16),
    (18, 15), (19, 18), (20, 17), (20, 19), (21, 20), (22, 21), (23, 17), (23, 22), (24, 19),
    (24, 22), (25, 23), (25, 24), (26, 15), (27, 2), (27, 26), (35, 27)]

/-- Slots with a true bit for each pair of input signals for the cell with a positive literal. -/
def values1 (x y : Bool) : List ℕ :=
  match x, y with
  | false, false =>
    [0, 1, 4, 6, 8, 10, 13, 15, 16, 19, 21, 23, 27, 28, 29, 30, 31, 32, 33, 34]
  | false, true =>
    [0, 3, 4, 7, 9, 11, 14, 17, 18, 21, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35]
  | true, false =>
    [1, 2, 5, 6, 9, 12, 14, 16, 18, 20, 22, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35]
  | true, true =>
    [2, 3, 5, 7, 9, 13, 15, 17, 19, 21, 25, 28, 29, 30, 31, 32, 33, 34, 35]

/-- Slot coordinates for the cell with a negative literal. -/
def points2 : List Site :=
  [(0, -2424000), (-2424000, 0), (5, -1939187), (-1939190, 16), (-201983, -1656381),
    (-323174, -1454378), (-1656363, -201975), (-1454391, -323172), (-929176, -929169),
    (-888800, -888766), (-848381, -848363), (-444360, -1090760), (-1090778, -444400),
    (-484794, -484797), (-339327, -339354), (-193899, -193911), (-1632149, 185852),
    (-1397837, 379775), (-323162, 40418), (-379726, 266661), (-977648, 113144),
    (-888768, 323227), (-799886, 533310), (-913002, 985793), (-331277, 921156), (0, 2424000),
    (581781, -1236198), (1163553, -533278), (-2403794, -2359860), (-2403778, -2360463),
    (-2403760, -2360359), (-2403781, -2360255), (-2403800, -2360151), (-2403776, -2360047),
    (-2403791, -2359943), (2424000, 0), (149, -2423890), (2423953, 190), (2423964, 230),
    (2423911, 193)]

/-- Circuit arcs for the cell with a negative literal. -/
def arcs2 : List Arc :=
  [(2, 0), (3, 1), (4, 2), (5, 4), (6, 3), (7, 6), (8, 5), (8, 7), (9, 8), (10, 9), (11, 5),
    (11, 10), (12, 7), (12, 10), (13, 11), (13, 12), (14, 13), (15, 14), (16, 3), (17, 16),
    (18, 15), (19, 18), (20, 17), (20, 19), (21, 20), (22, 21), (23, 17), (23, 22), (24, 19),
    (24, 22), (25, 23), (25, 24), (26, 2), (27, 15), (27, 26), (35, 27)]

/-- Slots with a true bit for each pair of input signals for the cell with a negative literal. -/
def values2 (x y : Bool) : List ℕ :=
  match x, y with
  | false, false =>
    [0, 1, 4, 6, 8, 10, 13, 15, 16, 19, 21, 23, 26, 28, 29, 30, 31, 32, 33, 34, 35]
  | false, true =>
    [0, 3, 4, 7, 9, 11, 14, 17, 18, 21, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35]
  | true, false =>
    [1, 2, 5, 6, 9, 12, 14, 16, 18, 20, 22, 25, 27, 28, 29, 30, 31, 32, 33, 34]
  | true, true =>
    [2, 3, 5, 7, 9, 13, 15, 17, 19, 21, 25, 28, 29, 30, 31, 32, 33, 34, 35]
/-- Select `b` for mode one, `c` for mode two,
and `a` otherwise. -/
def select {α : Type} (k : ℕ) (a b c : α) : α := if k = 1 then b else if k = 2 then c else a

/-- Arcs within the circuit before adding any boundary attachments. -/
def core (k : ℕ) := select k arcs0 arcs1 arcs2

/-- The 40 locations, including the four slots reserved for the boundary. -/
def points (k : ℕ) := select k points0 points1 points2

/-- Local integer position at the given index, with the origin as default. -/
def site (k i : ℕ) := (points k).getD i (0,0)

/-- The Boolean table at a slot for input signals `x` from above and `y` from the left. -/
def state (k : ℕ) (x y : Bool) (i : ℕ) : Bool :=
  decide (i ∈ select k (values0 x y) (values1 x y) (values2 x y))

/-- The outgoing row signal adds a positive literal in mode one,
a negative literal in mode two, and otherwise leaves the signal unchanged. -/
def east (k : ℕ) (x y : Bool) : Bool := y || (k == 1 && x) || (k == 2 && !x)

private def good (k : ℕ) : Bool :=
  let es := core k
  decide es.Nodup &&
    (es.all fun e => decide (2 ≤ e.1 ∧ e.2 < e.1 ∧ e.1 < 36)) &&
    ((List.range 40).all fun i =>
      decide (entering es i ≤ 2 ∧ leaving es i ≤ 2 ∧ entering es i + leaving es i ≤ 3 ∧
        (i < 2 → entering es i = 1) ∧ (i = 25 ∨ i = 35 → entering es i = 0)))

private def logic (k : ℕ) (x y : Bool) : Bool :=
  let f := state k x y
  (f 0 == !x) && (f 1 == !y) && (f 25 == x) && (f 35 == east k x y) &&
    ((List.range 34).all fun i => f (i+2) == !((core k).any fun a => a.1 == (i+2) && f a.2))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3600000 in
-- Check all arc counts and twelve Boolean tables by kernel reduction.
private theorem checked (k : ℕ) :
    good k = true ∧ ∀ x y : Bool, logic k x y = true := by
  have h₀ : good 0 = true ∧ ∀ x y : Bool, logic 0 x y = true := by decide +kernel
  have h₁ : good 1 = true ∧ ∀ x y : Bool, logic 1 x y = true := by decide +kernel
  have h₂ : good 2 = true ∧ ∀ x y : Bool, logic 2 x y = true := by decide +kernel
  by_cases h : k = 1
  · rwa [h]
  by_cases h' : k = 2
  · rwa [h']
  have n1 : (k == 1) = false := by simp [h]
  have n2 : (k == 2) = false := by simp [h']
  simp only [good, logic, core, state, east, select, n1, n2, h, h', ite_false]
  exact h₀

/-- No ordered arc is repeated in the circuit. -/
theorem nodup (k : ℕ) : (core k).Nodup := by
  have h := (checked k).1
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-- Circuit arcs start in slots 2 through 35 and point to earlier slots. -/
theorem earlier {k : ℕ} {a : Arc} (h : a ∈ core k) : 2 ≤ a.1 ∧ a.2 < a.1 ∧ a.1 < 36 := by
  have hm := (checked k).1
  simp only [good, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
  exact hm.1.2 _ h

/-- Before adding attachments, each slot below 40 has in- and out-degrees
at most two and total degree at most three. Slots 0 and 1 each have
one incoming arc, and slots 25 and 35 have none. -/
theorem degrees (k : ℕ) {i : ℕ} (hi : i < 40) :
    entering (core k) i ≤ 2 ∧ leaving (core k) i ≤ 2 ∧
    entering (core k) i + leaving (core k) i ≤ 3 ∧
    (i < 2 → entering (core k) i = 1) ∧ (i = 25 ∨ i = 35 → entering (core k) i = 0) := by
  have hm := (checked k).1
  simp only [good, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
  exact hm.2 _ (List.mem_range.mpr hi)

/-- The table stores the negated inputs at 0 and 1, the column bit at
25, and the updated disjunction at 35. -/
theorem ports (k : ℕ) (x y : Bool) :
    state k x y 0 = !x ∧ state k x y 1 = !y ∧
    state k x y 25 = x ∧ state k x y 35 = east k x y := by
  have h := (checked k).2 x y
  simp only [logic, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- The NOR equations at the internal slots 2 through 35 of one circuit. -/
def Gates (k : ℕ) (f : ℕ → Bool) : Prop :=
  ∀ i, 2 ≤ i → i < 36 → (f i = true ↔ ¬∃ j, (i, j) ∈ core k ∧ f j = true)

/-- The Boolean table satisfies all internal gate equations. -/
theorem gates (k : ℕ) (x y : Bool) : Gates k (state k x y) := by
  intro i hi hu
  have h := (checked k).2 x y
  simp only [logic, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have he := h.2 (i-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hi] at he
  rw [he, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true]
  simp

/-- Any solution of the internal gate equations with the indicated
negated inputs coincides with the table throughout the first 36 slots. -/
theorem Gates.unique {k : ℕ} {f : ℕ → Bool} (h : Gates k f)
    {x y : Bool} (hx : f 0 = !x) (hy : f 1 = !y) :
    ∀ i < 36, f i = state k x y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases e : i = 0
    · rw [e, hx, (ports k x y).1]
    by_cases e' : i = 1
    · rw [e', hy, (ports k x y).2.1]
    have hl : 2 ≤ i := by omega
    rw [Bool.eq_iff_iff, h i hl hi, gates k x y i hl hi]
    apply not_congr
    exact exists_congr fun j => and_congr_right fun hj => by
      have lt : j < i := (earlier hj).2.1
      rw [ih j lt (lt.trans hi)]

/-- The directed triangle with an extra arc from its first vertex to a
signal admits a solution exactly when that signal is true. -/
theorem terminal (z : Bool) :
    (∃ u v w : Bool, u = (!(v || z)) ∧ v = (!w) ∧ w = (!u)) ↔ z = true := by
  cases z <;> decide

end Tile

end MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded
