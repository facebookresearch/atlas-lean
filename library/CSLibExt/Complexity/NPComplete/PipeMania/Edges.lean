/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.Geometry
public import CSLibExt.Complexity.NPComplete.PipeMania.Route

/-!
# Adjacencies of the PIPE MANIA board

Above the switches, two consecutive rows cannot both contain a horizontal segment. Two
consecutive columns cannot both contain a vertical leg. Thus every adjacency in that part
of the grid lies along one of the segments. Below, a coarser bound will suffice for counting.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open Switch

variable {c : List (List ℕ)} {p r : Port c} {q x y : ℕ}

/-- A column belonging to one of the two legs of a wire. -/
def Leg (c : List (List ℕ)) (p : Port c) (x : ℕ) : Prop :=
  x = startCol c p ∨ x = endCol c p

/-- The closed column interval of a horizontal segment. There is none on the cut wire. -/
def Bar (c : List (List ℕ)) (p : Port c) (x : ℕ) : Prop :=
  address (c := c) p ≠ (0, 0) ∧
    ((startCol c p ≤ x ∧ x ≤ endCol c p) ∨ (endCol c p ≤ x ∧ x ≤ startCol c p))

/-- Leg columns are divisible by four. -/
theorem Leg.align (hx : Leg c p x) : x % 4 = 0 := by
  rcases hx with rfl | rfl <;> simp only [startCol, endCol, input, column, address] <;> omega

/-- No two different wires share a leg column. -/
theorem Leg.unique (hp : Leg c p x) (hr : Leg c r x) : p = r := by
  by_contra h
  have a := input_spacing p r h
  have b := input_spacing (wire c p) (wire c r) (fun e => h ((wire_bijective c).1 e))
  have d := terminal_spacing p (wire c r)
  have e := terminal_spacing r (wire c p)
  unfold Leg startCol endCol at hp hr
  unfold startCol at d e
  omega

/-- Wire heights are at least five rows above the row of ports. -/
theorem high_wire (p : Port c) : 5 ≤ altitude c p := by
  have := (altitude_bounds p).1
  unfold pitch at this
  omega

/-- Two wire levels at distance less than one pitch must coincide. -/
theorem level_unique (h : altitude c p < altitude c r + pitch c.length)
    (h' : altitude c r < altitude c p + pitch c.length) : p = r := by
  by_contra hne
  have := altitude_spacing p r hne
  omega

/-- A free cell above the port row is on a leg or an uncut horizontal segment. -/
theorem above (hy : 16 < y) (hv : IsFree (board q c) (y, x)) :
    (∃ p, Leg c p x ∧ y ≤ 16 + altitude c p) ∨ (∃ p, Bar c p x ∧ y = 16 + altitude c p) := by
  obtain ⟨_, _, p, hp | hp⟩ := (free_iff _).mp hv
  · simp only [onWire, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    rcases hp with ⟨⟨_, h⟩, h'⟩ | ⟨⟨h, h'⟩, hlo⟩
    · exact Or.inl ⟨p, h', h⟩
    · exact Or.inr ⟨p, ⟨h, hlo⟩, h'⟩
  · simp only [onRing, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    omega

/-- Each vertical edge at or above row 16 is part of one leg. -/
theorem vertical_edge (hy : 16 ≤ y) (a : IsFree (board q c) (y, x))
    (b : IsFree (board q c) (y + 1, x)) : ∃ p, Leg c p x ∧ y < 16 + altitude c p := by
  rcases above (by omega : 16 < y + 1) b with ⟨p, hp, e⟩ | ⟨p, _, e⟩
  · exact ⟨p, hp, e⟩
  have := high_wire p
  have hG : 5 ≤ pitch c.length := by unfold pitch; omega
  rcases above (by omega : 16 < y) a with ⟨r, hr, er⟩ | ⟨r, _, er⟩
  · refine ⟨r, hr, ?_⟩
    by_cases h : p = r
    · subst r; omega
    have := altitude_spacing p r h
    omega
  · have : p = r := level_unique (by omega) (by omega)
    subst r
    omega

/-- Each horizontal edge strictly above the port row is part of one bar. -/
theorem horizontal_edge (hy : 16 < y) (a : IsFree (board q c) (y, x))
    (b : IsFree (board q c) (y, x + 1)) :
    ∃ p, y = 16 + altitude c p ∧ Bar c p x ∧ Bar c p (x + 1) := by
  have hG : 5 ≤ pitch c.length := by unfold pitch; omega
  rcases above hy a with ⟨p, hp, ep⟩ | ⟨p, hp, ep⟩ <;>
    rcases above hy b with ⟨r, hr, er⟩ | ⟨r, hr, er⟩
  · have := hp.align
    have := hr.align
    omega
  · refine ⟨r, er, ⟨hr.1, ?_⟩, hr⟩
    have hx := hp.align
    have ha := Leg.align (p := r) (x := startCol c r) (Or.inl rfl)
    have hb := Leg.align (p := r) (x := endCol c r) (Or.inr rfl)
    have := hr.2
    omega
  · refine ⟨p, ep, hp, hp.1, ?_⟩
    have hx := hr.align
    have ha := Leg.align (p := p) (x := startCol c p) (Or.inl rfl)
    have hb := Leg.align (p := p) (x := endCol c p) (Or.inr rfl)
    have := hp.2
    omega
  · have : p = r := level_unique (by omega) (by omega)
    subst r
    exact ⟨p, ep, hp, hr⟩

private theorem low (hy : y ≤ 16) (h : IsFree (board q c) (y, x)) :
    y = 0 ∨ y = 4 ∨ y = 16 ∨ x % 4 = 0 := by
  obtain ⟨_, _, p, hp | hp⟩ := (free_iff _).mp h
  · have he : 5 ≤ rise c.length (link c p).1 := high_wire p
    simp only [onWire, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    omega
  · simp only [onRing, address, column, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hp
    rcases hp with (((⟨_, h⟩ | h) | h) | ⟨_, h⟩) | h
    · rcases h with h | h <;> have he := of_decide_eq_true h <;> subst x <;> omega
    · omega
    · omega
    · rcases h with h | h <;> have he := of_decide_eq_true h <;> subst x <;> omega
    · omega

/-- Below the horizontal wires only rows 0, 4 and 16 contain horizontal edges. -/
theorem low_horizontal (hy : y ≤ 16) (a : IsFree (board q c) (y, x))
    (b : IsFree (board q c) (y, x + 1)) : y = 0 ∨ y = 4 ∨ y = 16 := by
  have := low hy a
  have := low hy b
  omega

/-- Vertical edges below the port row are restricted to columns divisible by four. -/
theorem low_vertical (hy : y < 16) (a : IsFree (board q c) (y, x))
    (b : IsFree (board q c) (y + 1, x)) : x % 4 = 0 := by
  have := low hy.le a
  have := low hy b
  omega

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
