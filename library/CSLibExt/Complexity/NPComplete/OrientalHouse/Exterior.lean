/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Orders

/-!
# Filling the exterior of the switch rectangles

All cores in a signal tile are in two horizontal bands below row 35. Move
vertically towards that row, sliding east along the bottom of a rectangle
when necessary. On row 35 move horizontally to the middle lane of the first
arm. Stop on meeting any run. This attaches only trees and does not change
the order of the contacts.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile

variable {m : Shape} {signalTile : Bool} {p : Point}

/-- The run list of a nonempty tile. -/
def drawing (m : Shape) (signalTile : Bool) := if signalTile then signal m else gate m

/-- Closed block square, centered at the origin. -/
def square : Box := ⟨(-260, -260), (260, 260)⟩

/-- A block on the exterior drawing, including junctions. -/
def Occupied (m : Shape) (signalTile : Bool) (p : Point) :=
  ∃ r ∈ drawing m signalTile, r.box.Has p

/-- The switch rectangles are holes in the exterior of a signal tile. -/
def Hole (m : Shape) (signalTile : Bool) (p : Point) :=
  signalTile = true ∧ ∃ b ∈ cores m, b.Has p

/-- Horizontal target once the vertical portion is complete. -/
def target (m : Shape) : ℤ := (centers m).headD 0

/-- Row of the bottom edge of the main switch rectangle. -/
def floorRow (m : Shape) : ℤ := 212 + 4 * (centers m).length

/-- The only two possible vertical spans of a core rectangle. -/
theorem bands (m : Shape) : -90 ≤ target m ∧ target m ≤ 0 ∧
    216 ≤ floorRow m ∧ floorRow m ≤ 224 ∧ ∀ b ∈ cores m, b.hi.1 < 260 ∧
      ((b.lo.2 = 69 ∧ b.hi.2 = 102) ∨ (b.lo.2 = 181 ∧ b.hi.2 = floorRow m)) := by
  cases m <;> decide +kernel

/-- Every nonempty template has a run at the target. -/
theorem anchor (m : Shape) (signalTile : Bool) : Occupied m signalTile (target m, 35) := by
  unfold Occupied
  simp only [Box.Has]
  cases m <;> cases signalTile <;> decide +kernel

/-- Move toward row 35 or east around an obstruction. On row 35 step toward the
target column, stepping west at the target itself. -/
noncomputable def guide (m : Shape) (signalTile : Bool) (p : Point) : Point := by
  classical
  exact if p.2 < 35 then (p.1, p.2 + 1)
    else if p.2 = 35 then (if p.1 < target m then p.1 + 1 else p.1 - 1, p.2)
    else if Hole m signalTile (p.1, p.2 - 1) then (p.1 + 1, p.2) else (p.1, p.2 - 1)

/-- The vertical distance dominates the cost of all horizontal steps on a row. -/
def rank (m : Shape) (p : Point) : ℕ :=
  521 * (p.2 - 35).natAbs + if p.2 = 35 then (p.1 - target m).natAbs else (260 - p.1).toNat

private theorem bypass (free : ¬ Hole m signalTile p)
    (h : Hole m signalTile (p.1, p.2 - 1)) :
    p.1 < 260 ∧ ¬ Hole m signalTile (p.1 + 1, p.2) := by
  obtain ⟨hs, a, ha, h₁⟩ := h
  obtain ⟨-, -, lo, hi, boxes⟩ := bands m
  obtain ⟨he, hb⟩ := boxes a ha
  have h₂ : ¬ a.Has p := fun hh => free ⟨hs, a, ha, hh⟩
  simp only [Box.Has] at h₁ h₂
  refine ⟨by omega, ?_⟩
  rintro ⟨-, b, h, hh⟩
  have := (boxes b h).2
  simp only [Box.Has] at hh
  omega

/-- The filler step stays in the exterior and strictly decreases rank on
any unoccupied exterior block. -/
theorem guide_step (hp : square.Has p) (free : ¬ Hole m signalTile p)
    (empty : ¬ Occupied m signalTile p) :
    let q := guide m signalTile p
    Neighbor p q ∧ square.Has q ∧ ¬ Hole m signalTile q ∧ rank m q < rank m p := by
  obtain ⟨lo, hi, -, -, boxes⟩ := bands m
  have low (q : Point) (hq : q.2 ≤ 35) : ¬ Hole m signalTile q := by
    rintro ⟨-, b, hb, h⟩
    have := (boxes b hb).2
    unfold Box.Has at h
    omega
  have ne : p.2 = 35 → p.1 ≠ target m := fun e eq =>
    empty (by rw [show p = (target m, 35) from Prod.ext eq e]; exact anchor _ _)
  have around := bypass free
  simp only [square, Box.Has] at hp
  dsimp only
  have safe : ¬ Hole m signalTile (guide m signalTile p) := by
    unfold guide
    split_ifs with a b c d
    · exact low _ (by dsimp; omega)
    · exact low _ (by dsimp; omega)
    · exact low _ (by dsimp; omega)
    · exact (around d).2
    · exact d
  refine ⟨?_, ?_, safe, ?_⟩
  · unfold guide
    split_ifs <;> simp [Neighbor]
  · unfold guide
    split_ifs with a b c d
    all_goals simp only [square, Box.Has]
    all_goals first | omega | have := around d; omega
  · unfold guide
    split_ifs with a b c d
    all_goals simp only [rank]; split_ifs
    all_goals first | omega | have := around d; omega

/-- A filler branch stops at the first occupied exterior block. -/
def Graft (m : Shape) (signalTile : Bool) (p q : Point) : Prop :=
  ¬ Occupied m signalTile p ∧ q = guide m signalTile p

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile
