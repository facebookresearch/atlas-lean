/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Wires

/-!
# Routing a switch to ordered outlets

Work in blocks of four cells, with columns increasing east and rows south.
Slot numbers increase clockwise, first across the top of the switch, then
back across its bottom. Each slot has a path of blocks to the north rim.
The paths meet neither each other nor the locations set aside for the seeds
and the cut. A rank on the remaining blocks describes how to fill the gaps
without ever attaching a branch to a reserved block.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

/-- Block column and row. -/
abbrev Point := ℤ × ℤ

/-- The two block positions share a side. -/
def Neighbor (a b : Point) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

namespace Core

variable {w : ℕ} (s : Fin (2 * w))

/-- Column of the pair of spokes at a slot. -/
def column : ℤ := if s.val < w then s.val else 2 * (w : ℤ) - 1 - s.val

/-- Column of the vertical trunk at a slot. -/
def outlet : ℤ := if s.val < w then -5 * ((w : ℤ) - s.val) else 7 + 5 * ((s.val : ℤ) - w)

/-- Number of vertical steps from the switch to the horizontal run. -/
def height : ℤ := if s.val < w then 2 + 2 * column s else 2 * ((w : ℤ) - column s)

/-- Signed row of the two bends. -/
def bend : ℤ := if s.val < w then -height s else height s

/-- Index of the second bend, counting the first step out of the switch as step one. -/
def elbow : ℤ := height s + if s.val < w then column s - outlet s else outlet s - column s

/-- Index of the last block, on the north rim. -/
def length : ℤ := elbow s + bend s + 29

/-- Position after `k` steps from the switch, up to `length s`. -/
def track (k : ℤ) : Point :=
  if k ≤ height s then (column s, if s.val < w then -k else k)
  else if k ≤ elbow s then
    (if s.val < w then column s - (k - height s) else column s + (k - height s), bend s)
  else (outlet s, bend s - (k - elbow s))

/-- At widths one through six, this rectangle contains the switch and its tracks,
with a two-block margin on each side and below the lowest bend. -/
def Inside (w : ℕ) (p : Point) : Prop :=
  -5 * (w : ℤ) - 2 ≤ p.1 ∧ p.1 ≤ 5 * (w : ℤ) + 4 ∧ -29 ≤ p.2 ∧ p.2 ≤ 2 * (w : ℤ) + 2

/-- Seed locations are west of a trunk. A cut is possible on the first trunk. -/
def Spur (cut : Bool) (p : Point) : Prop :=
  p.1 = outlet s - 1 ∧ (p.2 = -20 ∨ p.2 = -21 ∨ (cut ∧ s.val = 0 ∧ p.2 = -25))

/-- No filler attaches directly to a switch, a seed, or the cut leaf. -/
def Reserved (w : ℕ) (cut : Bool) (p : Point) : Prop :=
  (p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 < w) ∨ ∃ j : Fin (2 * w), Spur j cut p

/-- Blocks belonging to the ordinary tracks, including their two ends. -/
def OnTrack (w : ℕ) (p : Point) : Prop :=
  ∃ (j : Fin (2 * w)) (k : ℤ), 1 ≤ k ∧ k ≤ length j ∧ track j k = p

variable {s} {t : Fin (2 * w)} {a b : ℤ} {cut : Bool} {p : Point}

/-- The outlet order agrees with clockwise slot order, with at least five columns
between consecutive outlets. -/
theorem spaced (h : s < t) : outlet s + 5 ≤ outlet t := by
  unfold outlet
  split_ifs <;> omega

/-- At widths up to six the first bend is at most twelve rows from the switch,
and at least seventeen steps remain after the second bend. -/
theorem bounds (hw : w ≤ 6) (s : Fin (2 * w)) :
    2 ≤ height s ∧ height s < elbow s ∧ -12 ≤ bend s ∧ elbow s + 17 ≤ length s := by
  simp only [length, bend, elbow, height, column, outlet]
  split_ifs <;> omega

/-- Endpoints and first steps in the unrotated frame at widths up to six. -/
theorem ends (hw : w ≤ 6) (s : Fin (2 * w)) :
    track s 0 = (column s, 0) ∧ track s 1 = (column s, if s.val < w then -1 else 1) ∧
    track s (length s) = (outlet s, -29) := by
  have h := bounds hw s
  refine ⟨?_, ?_, ?_⟩
  · rw [track, ite_eq_left (by omega)]
    simp
  · rw [track, ite_eq_left (by omega)]
  · rw [track, ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    unfold length
    omega

/-- At widths up to six, rows `−29 ≤ y < −12` have the indicated index on the trunk. -/
theorem trunk (hw : w ≤ 6) (s : Fin (2 * w)) {y : ℤ} (hy : -29 ≤ y) (hy' : y < -12) :
    1 ≤ length s - (29 + y) ∧ length s - (29 + y) ≤ length s ∧
    track s (length s - (29 + y)) = (outlet s, y) := by
  have h := bounds hw s
  unfold length at *
  refine ⟨by omega, by omega, ?_⟩
  rw [track, ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

/-- At widths up to six, consecutive indices give adjacent blocks, even at a bend. -/
theorem unit_step (hw : w ≤ 6) (s : Fin (2 * w)) (k : ℤ) :
    Neighbor (track s k) (track s (k + 1)) := by
  by_cases hs : s.val < w <;>
    simp only [Neighbor, track, bend, elbow, height, column, outlet, hs, ite_true, ite_false] <;>
    split_ifs <;> simp only [true_and, true_or] <;> omega

set_option maxHeartbeats 1500000 in
-- There are three linear pieces on each of the two paths, in four pairs of orientations.
/-- At widths up to six, positive track indices give distinct blocks across all slots,
even beyond the north rim. -/
theorem separated (hw : w ≤ 6) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (eq : track s a = track t b) : s = t ∧ a = b := by
  by_cases hs : s.val < w <;> by_cases ht : t.val < w <;>
    simp only [track, elbow, bend, height, outlet, column, hs, ht, ite_true, ite_false,
      Fin.ext_iff] at eq ⊢ <;>
    split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega

/-- Up to width six, every track block lies in the core outside the reserved locations. -/
theorem clear (hw : w ≤ 6) (h : OnTrack w p) (cut : Bool) :
    Inside w p ∧ ¬ Reserved w cut p := by
  obtain ⟨s, k, hk, hk', rfl⟩ := h
  have geo : Inside w (track s k) ∧
      ¬ ((track s k).2 = 0 ∧ 0 ≤ (track s k).1 ∧ (track s k).1 < w) ∧
      ((track s k).2 < -12 → (track s k).1 = outlet s) := by
    by_cases hs : s.val < w <;>
      simp only [Inside, track, length, bend, elbow, height, outlet, column, hs, ite_true,
        ite_false] at hk' ⊢ <;> split_ifs <;> dsimp only <;> omega
  refine ⟨geo.1, not_or.mpr ⟨geo.2.1, ?_⟩⟩
  rintro ⟨j, he, hy⟩
  have hx := geo.2.2 (by omega)
  rcases lt_trichotomy s j with lt | rfl | gt
  · have := spaced lt; omega
  · omega
  · have := spaced gt; omega

/-- At widths up to six, each spur lies in the core, belongs to one slot and
is one column west of that slot's track. -/
theorem spur (hw : w ≤ 6) (h : Spur s cut p) : Inside w p ∧
    (∀ t : Fin (2 * w), Spur t cut p → s = t) ∧
    ∃ k, 1 ≤ k ∧ k ≤ length s ∧ track s k = (p.1 + 1, p.2) := by
  obtain ⟨hx, hy⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · unfold Inside
    unfold outlet at hx
    split at hx <;> omega
  · rintro t ⟨ht, -⟩
    rcases lt_trichotomy s t with lt | eq | gt
    · have := spaced lt; omega
    · exact eq
    · have := spaced gt; omega
  · obtain ⟨ha, hb, he⟩ := trunk hw s (y := p.2) (by omega) (by omega)
    exact ⟨_, ha, hb, by rw [he, hx, sub_add_cancel]⟩

/-- An unused block moves up from the bottom margin or out of the reserved
rows before heading horizontally towards the last trunk. -/
def guide (w : ℕ) (p : Point) : Point :=
  if 2 * (w : ℤ) < p.2 ∨ p.2 = -21 ∨ p.2 = -25 then (p.1, p.2 - 1)
  else if p.2 = 0 ∨ p.2 = -20 then (p.1, p.2 + 1)
  else if p.1 < 5 * (w : ℤ) + 2 then (p.1 + 1, p.2) else (p.1 - 1, p.2)

/-- Distance to the last trunk plus a penalty for the margin and reserved rows. -/
def rank (w : ℕ) (p : Point) : ℕ :=
  (p.1 - (5 * (w : ℤ) + 2)).natAbs + (p.2 - 2 * (w : ℤ)).toNat +
    if p.2 = -21 ∨ p.2 = -25 ∨ p.2 = 0 ∨ p.2 = -20 then 1 else 0

/-- At widths one through six, the guide from an off-track core block leads to an
unreserved neighbor in the core with strictly smaller rank. -/
theorem filler (hw : 1 ≤ w) (hw' : w ≤ 6) (hp : Inside w p) (hn : ¬ OnTrack w p) (cut : Bool) :
    Neighbor p (guide w p) ∧ Inside w (guide w p) ∧ ¬ Reserved w cut (guide w p) ∧
    rank w (guide w p) < rank w p := by
  have right : p.2 ≤ 2 * (w : ℤ) → p.1 ≠ 5 * (w : ℤ) + 2 := by
    intro hy hx
    let j : Fin (2 * w) := ⟨2 * w - 1, by omega⟩
    have hj : ¬ j.val < w := by dsimp [j]; omega
    have he : outlet j = p.1 := by rw [outlet, ite_eq_right hj]; dsimp [j]; omega
    have hb : bend j = 2 * (w : ℤ) := by
      simp only [bend, height, column, hj, ite_false]
      dsimp only [j]
      omega
    have hd := bounds hw' j
    unfold Inside at hp
    apply hn
    refine ⟨j, elbow j + bend j - p.2, by omega, by unfold length; omega, ?_⟩
    have hz : elbow j = height j + (outlet j - column j) := by rw [elbow, ite_eq_right hj]
    rw [track, ite_eq_right (by omega)]
    split
    · rw [Prod.ext_iff]
      dsimp only
      omega
    · rw [Prod.ext_iff]
      dsimp only
      omega
  have safe : (guide w p).2 ≠ 0 ∧ (guide w p).2 ≠ -20 ∧
      (guide w p).2 ≠ -21 ∧ (guide w p).2 ≠ -25 := by
    unfold guide
    split_ifs <;> dsimp only <;> omega
  have valid : ¬ Reserved w cut (guide w p) := by
    rintro (⟨e, -⟩ | ⟨j, -, e⟩) <;> omega
  refine ⟨?_, ?_, valid, ?_⟩
  · unfold Neighbor guide
    split_ifs <;> dsimp only <;> omega
  · unfold Inside at hp ⊢
    unfold guide
    split_ifs <;> dsimp only <;> omega
  · have no : ¬ ((guide w p).2 = -21 ∨ (guide w p).2 = -25 ∨ (guide w p).2 = 0 ∨
        (guide w p).2 = -20) := by omega
    unfold rank
    rw [ite_eq_right no]
    unfold guide
    split_ifs <;> dsimp only <;> omega

end Core

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
