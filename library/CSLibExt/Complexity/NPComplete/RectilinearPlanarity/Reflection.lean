/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Arches
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.BoxTracks

/-!
# A padded mesh with reflected weights

Reflect across the boundary between the two halves. Horizontal
flow keeps its sign, and vertical flow changes sign. Store the
vertical flow on east links and minus the horizontal flow on
north links, so that conservation becomes zero curl.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

/-- Half-width, reserving two junction columns and three blank ones. -/
def half (c : ℕ) := c + 5

/-- The mesh of cells for the gates, their reflections, and both sets
of arches, with a blank margin on all four sides. -/
def board (c n : ℕ) : Mesh :=
  ⟨half c + half c, rowBase c n + c + 3, by unfold half; omega, by omega⟩

/-- Column index on the right half for the cell column at `x`. -/
def cellX (c x : ℕ) := if x < half c then half c - 1 - x else x - half c

/-- Index on the right half for the boundary just left of column `x`. -/
def wallX (c x : ℕ) := if x < half c then half c - x else x - half c

/-- Unsigned weights on the full board. -/
def weights (c : ℕ) (gs : List Gate) (e : Link) :=
  if e.2 then wireWH c gs (wallX c e.1.1) e.1.2
  else wireWV c gs.length (cellX c e.1.1) e.1.2

/-- Signed link values after reflection and passage to mesh coordinates. -/
def reflected (c : ℕ) (gs : List Gate) (a : ℕ → Bool) (e : Link) : ℤ :=
  if e.2 then -wireH c gs a (wallX c e.1.1) e.1.2
  else if e.1.1 < half c then -wireV c gs a (cellX c e.1.1) e.1.2
  else wireV c gs a (cellX c e.1.1) e.1.2

/-- The reflected weights fit the device range and padding condition. -/
theorem weights_padded (c : ℕ) (gs : List Gate) :
    (board c gs.length).Padded (weights c gs) := by
  constructor
  · rintro ⟨⟨x,y⟩, _ | _⟩ _
    · exact (wire_small c gs _ y).1
    · exact (wire_small c gs _ y).2
  · rintro ⟨⟨x,y⟩, _ | _⟩ _ hb
    · apply (wire_blank c gs (cellX c x) y ?_).1
      simp only [board, half] at hb
      unfold cellX half
      split <;> omega
    · apply (wire_blank c gs (wallX c x) y ?_).2
      simp only [board, half] at hb
      unfold wallX half
      split <;> omega

/-- Reflection realizes each weight in magnitude. -/
theorem reflected_size (c : ℕ) (gs : List Gate) (a : ℕ → Bool) (e : Link) :
    (reflected c gs a e).natAbs = weights c gs e := by
  rcases e with ⟨⟨x,y⟩, _ | _⟩
  · simp only [reflected, weights, Bool.false_eq_true, ↓reduceIte]
    split <;> simpa only [Int.natAbs_neg] using (wire_sizes c gs a (cellX c x) y).1
  · simpa [reflected,weights] using (wire_sizes c gs a (wallX c x) y).2

/-- A solution of a bounded gate list gives zero curl at every natural index pair,
including the seam of the reflection. -/
theorem reflected_curl {c : ℕ} {gs : List Gate} {a : ℕ → Bool}
    (hg : Bounded c gs) (ha : ∀ g ∈ gs, Gate.holds g a) (x y : ℕ) :
    curl (reflected c gs a) x y = 0 := by
  have h := wire_conserve hg ha (cellX c x) y
  by_cases hx : x < half c
  · have h₁ : wallX c x = cellX c x + 1 := by unfold wallX cellX; split <;> omega
    have h₂ : wallX c (x + 1) = cellX c x := by unfold wallX cellX; split_ifs <;> omega
    simp only [curl, reflected, east, north, hx, h₁, h₂, Bool.false_eq_true, ↓reduceIte]
    omega
  · have h₁ : wallX c x = cellX c x := by simp [cellX, wallX, hx]
    have h₂ : wallX c (x + 1) = cellX c x + 1 := by unfold wallX cellX; split_ifs <;> omega
    simp only [curl, reflected, east, north, hx, h₁, h₂, Bool.false_eq_true, ↓reduceIte]
    omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
