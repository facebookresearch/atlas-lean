/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.Positions

/-!
# Overlaps of the grid tracks

Half-open wire and gap intervals count each port in just one block. Away from the port row,
only a horizontal segment and the interior of a vertical leg can share a tile.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open Switch

variable {c : List (List ℕ)} {s : Finset (Fin c.length)} {p r : Port c} {j k q : ℕ}

/-- The output of any port and the input of any port are at least four columns apart. -/
theorem terminal_spacing (p r : Port c) :
    startCol c p + 4 ≤ input c r ∨ input c r + 4 ≤ startCol c p := by
  unfold startCol
  by_cases h : p = r
  · subst r; omega
  · have := input_spacing _ _ h
    omega

private theorem col_bounds (p : Port c) :
    40 * p.1.val + 4 ≤ input c p ∧ input c p ≤ 40 * p.1.val + 28 ∧
      input c p + 4 < 40 * c.length := by
  simp only [input, column, address]
  omega

/-- A gap remains inside its own switch box up to the destination. -/
theorem gap_box (p : Port c) (b : Bool) (h : j < gapLength p.2 b) :
    (gapPoint c p b j).1 ≤ 16 ∧ 40 * p.1.val ≤ (gapPoint c p b j).2 ∧
    (gapPoint c p b j).2 ≤ 40 * p.1.val + 36 := by
  simp only [gapLength] at h
  simp only [gapPoint, input, column, address]
  split_ifs at * <;> dsimp only <;> omega

private theorem gap_not_output (p : Port c) (b : Bool) (h : j < gapLength p.2 b) (r : Port c) :
    gapPoint c p b j ≠ (16, startCol c r) := by
  simp only [gapLength] at h
  simp only [gapPoint, startCol, input, column, address, Ne]
  split_ifs at * <;> simp only [Prod.mk.injEq] <;> omega

set_option maxHeartbeats 600000 in
-- Split both piecewise coordinate functions before comparing the two positions.
private theorem gap_unique (p r : Port c) (b : Bool) (hj : j < gapLength p.2 b)
    (hk : k < gapLength r.2 b) (hi : p.1 = r.1)
    (e : gapPoint c p b j = gapPoint c r b k) : p = r ∧ j = k := by
  simp only [gapLength] at hj hk
  simp only [gapPoint, input, column, address, hi] at e
  have h : p.2 = r.2 ∧ j = k := by
    split_ifs at * <;> simp only [Prod.mk.injEq] at e <;> omega
  exact ⟨Prod.ext hi h.1, h.2⟩

/-- All gap visits of a fixed switch selection have distinct coordinates. -/
theorem gap_inj (hj : j < span c s (p, true)) (hk : k < span c s (r, true))
    (e : point c s (p, true) j = point c s (r, true) k) : p = r ∧ j = k := by
  rw [span_gap] at hj hk
  simp only [point, ↓reduceIte] at e
  have a := gap_box p _ hj
  have b := gap_box r _ hk
  rw [e] at a
  have hi : p.1 = r.1 := by omega
  rw [hi] at hj e
  exact gap_unique p r _ hj hk hi e

/-- Everything on a gap before its final endpoint is a free tile. -/
theorem gap_free (p : Port c) (b : Bool) (h : j < gapLength p.2 b) :
    IsFree (board q c) (gapPoint c p b j) := by
  have a := gap_box p b h
  rw [free_iff]
  refine ⟨by omega, by omega, ?_⟩
  by_cases hx : b = true ∧ p.2 = 0 ∧ 72 < j
  · refine ⟨(p.1, 3), Or.inr ?_⟩
    obtain ⟨rfl, hp, hj⟩ := hx
    simp [gapLength, hp] at h
    simp [onRing, gapPoint, input, address, column, hp, show ¬j ≤ 4 by omega,
      show ¬j ≤ 20 by omega, show ¬j ≤ 56 by omega, show ¬j ≤ 72 by omega]
    omega
  · refine ⟨p, Or.inr ?_⟩
    cases b <;> simp [gapLength] at h <;>
      simp only [gapPoint, input, address, column, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs at * <;> simp [onRing, column] <;> try omega
    exact (hx ⟨rfl, by omega, by omega⟩).elim

private theorem wire_location (p : Port c) (hj : j < 2 * altitude c p + across c p) :
    let v := wirePoint c p j
    let a := startCol c p
    let b := endCol c p
    let h := altitude c p
    let d := across c p
    (j ≤ h ∧ v.1 = 16 + j ∧ v.2 = a) ∨
    (h < j ∧ j < h + d ∧ v.1 = 16 + h ∧
      ((a < b ∧ a < v.2 ∧ v.2 < b ∧ v.2 = a + (j - h)) ∨
       (b < a ∧ b < v.2 ∧ v.2 < a ∧ v.2 = a - (j - h)))) ∨
    (h + d ≤ j ∧ v.1 = 16 + (2 * h + d - j) ∧ v.2 = b) := by
  have hd := across_cases p
  dsimp only [wirePoint]
  split_ifs <;> dsimp only <;> omega

/-- Every wire visit is a free tile, including both tips at the cut. -/
theorem wire_free (p : Port c) (hj : j < 2 * altitude c p + across c p) :
    IsFree (board q c) (wirePoint c p j) := by
  have hv := wire_location p hj
  have ha : startCol c p < 40 * c.length := (col_bounds p).2.2
  have hb : endCol c p < 40 * c.length := by
    unfold endCol
    have := col_bounds (wire c p)
    omega
  have hd := across_cases p
  have hh := altitude_bounds p
  rw [free_iff]
  refine ⟨by omega, by omega, p, Or.inl ?_⟩
  let v := wirePoint c p j
  change (decide (16 ≤ v.1) && decide (v.1 ≤ 16 + altitude c p) &&
    (decide (v.2 = startCol c p) || decide (v.2 = endCol c p)) ||
    (decide (address (c := c) p ≠ (0, 0)) && decide (v.1 = 16 + altitude c p) &&
      ((decide (startCol c p ≤ v.2) && decide (v.2 ≤ endCol c p)) ||
        (decide (endCol c p ≤ v.2) && decide (v.2 ≤ startCol c p))))) = true
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, v]
  rcases hv with h | h | h
  · left; omega
  · right
    have he : address (c := c) p ≠ (0, 0) := by
      rcases hd with h' | h'
      · omega
      · exact h'.1
    exact ⟨⟨he, h.2.2.1⟩, by omega⟩
  · left; omega

private theorem gap_wire_ne (p r : Port c) (b : Bool) (hj : j < gapLength p.2 b)
    (hk : k < 2 * altitude c r + across c r) : gapPoint c p b j ≠ wirePoint c r k := by
  intro e
  have a := gap_box p b hj
  rw [e] at a
  have hv := wire_location r hk
  have h := altitude_bounds r
  have : 0 < pitch c.length := by unfold pitch; omega
  have hz : k = 0 := by omega
  subst k
  apply gap_not_output p b hj r
  simpa [wirePoint] using e

/-- Interior of the horizontal part of a wire, excluding both bends. -/
def Horizontal (c : List (List ℕ)) (p : Port c) (j : ℕ) : Prop :=
  altitude c p < j ∧ j < altitude c p + across c p

/-- Interior of one of the two vertical legs, excluding bends, tips, and ports. -/
def Vertical (c : List (List ℕ)) (p : Port c) (j : ℕ) : Prop :=
  (0 < j ∧ j < altitude c p) ∨
    (altitude c p + across c p < j ∧ j < 2 * altitude c p + across c p)

set_option maxHeartbeats 800000 in
-- Compare the two legs and the horizontal part of each of two wires.
private theorem wire_meet (p r : Port c) (hj : j < 2 * altitude c p + across c p)
    (hk : k < 2 * altitude c r + across c r) (e : wirePoint c p j = wirePoint c r k) :
    (p = r ∧ j = k) ∨ (Horizontal c p j ∧ Vertical c r k) ∨
      (Vertical c p j ∧ Horizontal c r k) := by
  have a := wire_location p hj
  have b := wire_location r hk
  rw [e] at a
  have hp : 0 < pitch c.length := by unfold pitch; omega
  have h₁ := altitude_bounds p
  have h₂ := altitude_bounds r
  unfold Horizontal Vertical
  by_cases h : p = r
  · subst r
    have := leg_spacing p
    left
    exact ⟨rfl, by omega⟩
  have ht := altitude_spacing p r h
  have hse : startCol c p ≠ endCol c r := by
    have := terminal_spacing p (wire c r)
    unfold endCol
    omega
  have hes : startCol c r ≠ endCol c p := by
    have := terminal_spacing r (wire c p)
    unfold endCol
    omega
  have hss : startCol c p ≠ startCol c r := by
    have := input_spacing p r h
    unfold startCol
    omega
  have hee : endCol c p ≠ endCol c r := by
    have := input_spacing (wire c p) (wire c r) (fun he => h ((wire_bijective c).1 he))
    unfold endCol
    omega
  right
  omega

/-- All visit coordinates are free. -/
theorem project_free (v : Visit c s) : IsFree (board q c) (project v) := by
  obtain ⟨⟨p, _ | _⟩, ⟨j, hj⟩⟩ := v
  · rw [span_wire] at hj
    exact wire_free p hj
  · exact gap_free p _ hj

/-- Distinct visits to one tile must lie strictly inside transverse wire segments. -/
theorem project_cross {u v : Visit c s} (hne : u ≠ v) (e : project u = project v) :
    u.1.2 = false ∧ v.1.2 = false ∧
      ((Horizontal c u.1.1 u.2.val ∧ Vertical c v.1.1 v.2.val) ∨
        (Vertical c u.1.1 u.2.val ∧ Horizontal c v.1.1 v.2.val)) := by
  obtain ⟨⟨p, b⟩, ⟨j, hj⟩⟩ := u
  obtain ⟨⟨r, d⟩, ⟨k, hk⟩⟩ := v
  cases b <;> cases d
  · have a := hj
    have g := hk
    rw [span_wire] at a g
    refine ⟨rfl, rfl, ?_⟩
    rcases wire_meet p r a g e with ⟨rfl, rfl⟩ | h
    · exact (hne rfl).elim
    · exact h
  · have a := hj
    rw [span_wire] at a
    exact (gap_wire_ne r p _ hk a e.symm).elim
  · have a := hk
    rw [span_wire] at a
    exact (gap_wire_ne p r _ hj a e).elim
  · obtain ⟨rfl, rfl⟩ := gap_inj hj hk e
    exact (hne rfl).elim

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
