/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.Trace
import Mathlib.Tactic.FinCases

/-!
# Coordinates of the PIPE MANIA visits

The ring gaps are drawn in rows 0 to 16. Every wire consists of two vertical legs and,
except on the cut wire, a horizontal segment at a level unique to that wire. The missing
horizontal segment corresponds to a jump from the tail back to the source.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open Switch

variable {c : List (List ℕ)} {s : Finset (Fin c.length)} {q : ℕ}

/-- Column of the input at port `p`. Its paired output is four columns to the right. -/
def input (c : List (List ℕ)) (p : Port c) : ℕ := column (address (c := c) p)

/-- Column of the outgoing leg of the wire from `p`. -/
def startCol (c : List (List ℕ)) (p : Port c) : ℕ := input c p + 4

/-- Column of the incoming leg at the destination of the wire from `p`. -/
def endCol (c : List (List ℕ)) (p : Port c) : ℕ := input c (wire c p)

/-- Height of a horizontal segment above the row of ports, or of the endpoints at the cut. -/
def altitude (c : List (List ℕ)) (p : Port c) : ℕ := rise c.length (address (c := c) p)

/-- The horizontal step count, with the jump across the cut counted as one. -/
def across (c : List (List ℕ)) (p : Port c) : ℕ :=
  if address (c := c) p = (0, 0) then 1 else
    startCol c p - endCol c p + (endCol c p - startCol c p)

/-- The point `j` steps from an input in the selected or unselected direction along the ring.
At `gapLength` the coordinate is already on the next wire. -/
def gapPoint (c : List (List ℕ)) (p : Port c) (b : Bool) (j : ℕ) : ℕ × ℕ :=
  let x := input c p
  if b then
    if p.2 ≠ 0 ∨ j ≤ 4 then (16, x - j)
    else if j ≤ 20 then (20 - j, x - 4)
    else if j ≤ 56 then (0, x - 4 + (j - 20))
    else if j ≤ 72 then (j - 56, x + 32)
    else (16, x + 32 - (j - 72))
  else if j ≤ 12 then (16 - j, x)
  else if j ≤ 16 then (4, x + (j - 12))
  else (j - 12, x + 4)

/-- The point `j` steps along a wire, with the cut treated as an extra step. -/
def wirePoint (c : List (List ℕ)) (p : Port c) (j : ℕ) : ℕ × ℕ :=
  let a := startCol c p
  let b := endCol c p
  let h := altitude c p
  let d := across c p
  if j ≤ h then (16 + j, a)
  else if j < h + d then (16 + h, if a ≤ b then a + (j - h) else a - (j - h))
  else (16 + (2 * h + d - j), b)

/-- Coordinates on a block, including its final endpoint at the length of the block. -/
def point (c : List (List ℕ)) (s : Finset (Fin c.length)) (b : Port c × Bool) (j : ℕ) : ℕ × ℕ :=
  if b.2 then gapPoint c b.1 (decide (b.1.1 ∈ s)) j else wirePoint c b.1 j

/-- The coordinate of a visit. Distinct visits that project to a common tile will have to be
accounted for by a horizontal and a vertical passage. -/
def project (v : Visit c s) : ℕ × ℕ := point c s v.1 v.2.val

/-- The columns of any two inputs are either equal at the same port or at least eight apart. -/
theorem input_spacing (p r : Port c) (h : p ≠ r) :
    input c p + 8 ≤ input c r ∨ input c r + 8 ≤ input c p := by
  simp only [input, column, address]
  have : p.1 ≠ r.1 ∨ p.2 ≠ r.2 := by contrapose! h; exact Prod.ext h.1 h.2
  omega

/-- The two vertical legs of a wire lie at least four columns apart. -/
theorem leg_spacing (p : Port c) :
    startCol c p + 4 ≤ endCol c p ∨ endCol c p + 4 ≤ startCol c p := by
  unfold startCol endCol
  by_cases h : p = wire c p
  · rw [← h]; omega
  · have := input_spacing p _ h
    omega

private def rank (c : List (List ℕ)) (p : Port c) : ℕ :=
  if address (c := c) p = (0, 0) then 4 * c.length + 1 else 4 * p.1.val + p.2.val + 1

private theorem altitude_eq (p : Port c) : altitude c p = rank c p * pitch c.length := by
  by_cases h : address (c := c) p = (0, 0) <;>
    simp only [altitude, rise, rank, h, height, ↓reduceIte]
  rfl

/-- Each wire has positive height, and its legs fit within the board. -/
theorem altitude_bounds (p : Port c) : pitch c.length ≤ altitude c p ∧
    altitude c p ≤ height c.length := by
  have h : 1 ≤ rank c p ∧ rank c p ≤ 4 * c.length + 1 := by
    unfold rank
    split <;> omega
  rw [altitude_eq, height]
  exact ⟨by simpa using Nat.mul_le_mul_right (pitch c.length) h.1,
    Nat.mul_le_mul_right _ h.2⟩

/-- Horizontal wire levels, including the level of the two cut tips, differ by at least a
full pitch. -/
theorem altitude_spacing (p r : Port c) (hne : p ≠ r) :
    altitude c p + pitch c.length ≤ altitude c r ∨
      altitude c r + pitch c.length ≤ altitude c p := by
  have h : rank c p ≠ rank c r := by
    have : p.1 ≠ r.1 ∨ p.2 ≠ r.2 := by contrapose! hne; exact Prod.ext hne.1 hne.2
    simp only [rank, address, Prod.mk.injEq]
    split_ifs <;> omega
  rw [altitude_eq, altitude_eq, ← Nat.succ_mul, ← Nat.succ_mul]
  exact (lt_or_gt_of_ne h).imp (Nat.mul_le_mul_right _) (Nat.mul_le_mul_right _)

/-- An uncut wire traverses the difference of its endpoint columns. -/
theorem across_cases (p : Port c) :
    (address (c := c) p = (0, 0) ∧ across c p = 1) ∨
      (address (c := c) p ≠ (0, 0) ∧ 4 ≤ across c p ∧
        (startCol c p + across c p = endCol c p ∨ endCol c p + across c p = startCol c p)) := by
  have := leg_spacing p
  unfold across
  split
  · exact Or.inl ⟨by assumption, rfl⟩
  · exact Or.inr ⟨by assumption, by omega, by omega⟩

/-- A wire block has one step per unit of each leg and its traverse. -/
theorem span_wire (p : Port c) : span c s (p, false) = 2 * altitude c p + across c p := by
  by_cases h : address (c := c) p = (0, 0) <;>
    simp [span, cost, altitude, link, across, startCol, endCol, input, h]

/-- A gap block has the length for its input slot and its switch setting. -/
theorem span_gap (p : Port c) :
    span c s (p, true) = gapLength p.2 (decide (p.1 ∈ s)) := rfl

/-- Coordinates at the boundary of successive blocks agree. -/
theorem point_end (b : Port c × Bool) :
    point c s b (span c s b) = point c s (follow c s b) 0 := by
  obtain ⟨p, _ | _⟩ := b
  · have h := altitude_bounds p
    have ha : 0 < pitch c.length := by unfold pitch; omega
    have h₁ : ¬2 * altitude c p + across c p ≤ altitude c p := by omega
    have h₂ : ¬2 * altitude c p + across c p < altitude c p + across c p := by omega
    rw [span_wire]
    simp [point, follow, wirePoint, gapPoint, h₁, h₂, endCol]
  · obtain ⟨i, k⟩ := p
    rw [span_gap]
    by_cases h : i ∈ s <;> fin_cases k <;>
      simp [point, follow, shift, gapLength, wirePoint, gapPoint, startCol, input, address,
        column, h]

/-- The next visit always projects to the next coordinate, also at the end of a block. -/
theorem project_advance (v : Visit c s) : project (advance v) = point c s v.1 (v.2.val + 1) := by
  unfold advance
  split
  · rfl
  · have h : v.2.val + 1 = span c s v.1 := by have := v.2.isLt; omega
    rw [h, point_end]
    rfl

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
