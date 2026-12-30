/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Blocks

/-!
# Bars with prescribed vertical contacts

A contiguous horizontal bar transmits a single freely chosen bit to all its live
contacts. A blank interval fills the space between bars without adding any contacts.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

open Slots

/-- One row of `w` blank tiles. -/
def blanks (w : ℕ) : Block := ⟨1, w, fun _ _ => .blank⟩

/-- Blank columns have no signal at either edge. -/
theorem blanks_realizes (w : ℕ) :
    (blanks w).Realizes (fun u v => u = List.replicate w none ∧ v = List.replicate w none) where
  positive := Nat.zero_lt_one
  lengths := by rintro _ _ ⟨rfl, rfl⟩; simp [blanks]
  sound := by
    intro s r x _
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_, ?_⟩ <;> intro j hj b hb <;> simp at hb
  complete := by
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨{
      tile := fun _ _ => .blank
      shape := fun _ _ _ _ => rfl
      horizontal := fun _ _ _ _ => rfl
      vertical := fun _ _ _ _ => rfl
      west := fun _ _ _ => rfl
      east := fun _ _ _ => rfl
      top := by simp [Stamp.top]
      bottom := by simp [Stamp.bottom]
    }⟩

/-- A contact list of width `w`, carrying `b` exactly at positions selected by `live`. -/
def ports (w : ℕ) (live : ℕ → Bool) (b : Bool) : Contacts :=
  (List.range w).map fun j => if live j then some b else none

/-- A single row of linked bar tiles, with upper and lower contacts prescribed
by `n` and `s` at each of the `w` columns. -/
def bus (w : ℕ) (n s : ℕ → Bool) : Block :=
  ⟨1, w, fun _ j => .bar (decide (0 < j)) (decide (j + 1 < w)) (n j) (s j)⟩

variable {w : ℕ} {n d : ℕ → Bool} {s : Slots} {r x : ℕ}

private structure Carries (w : ℕ) (n d : ℕ → Bool) (s : Slots) (r x j : ℕ) (b : Bool) : Prop where
  west : 0 < j → s.Pair (r + 8) (x + 26 * j) b
  east : j + 1 < w → s.Pair (r + 8) (x + 26 * j + 24) b
  top : n j → s.Signal r (x + 26 * j + 12) b
  bottom : d j → s.Signal (r + 17) (x + 26 * j + 12) (!b)

private theorem read_bar (h : (bus w n d).Matches s r x) (j : ℕ) (hj : j < w) :
    ∃ b, Carries w n d s r x j b := by
  have hits (y : ℕ) (hy : y < 18) := h 0 (by exact Nat.zero_lt_one) j hj y hy
  simp only [bus, Nat.mul_zero, Nat.add_zero] at hits
  obtain ⟨b, pair, left, right⟩ := Slots.bar (left := decide (0 < j))
    (right := decide (j + 1 < w)) (r := r + 8) (x := x + 26 * j) (s := s)
    (by simpa [Shape.gaps] using hits 8 (by decide))
    (by simpa [Shape.gaps] using hits 9 (by decide))
  refine ⟨b, fun hj => left (decide_eq_true hj), fun hj => right (decide_eq_true hj), ?_, ?_⟩
  · intro hn
    apply pair.north
    intro y hy
    simpa [Shape.gaps, hn, hy, show y ≠ 8 by omega, show y ≠ 9 by omega] using hits y (by omega)
  · intro hd
    apply pair.south
    intro y hy
    simpa [Shape.gaps, hd, show 9 < 10 + y by omega, show 10 + y ≠ 8 by omega,
      show 10 + y ≠ 9 by omega, Nat.add_assoc] using hits (10 + y) (by omega)

private theorem read_bus (hw : 0 < w) (h : (bus w n d).Matches s r x) :
    ∃ b, ∀ j < w, Carries w n d s r x j b := by
  obtain ⟨b, hb⟩ := read_bar h 0 hw
  refine ⟨b, ?_⟩
  intro j hj
  induction j with
  | zero => exact hb
  | succ j ih =>
    obtain ⟨a, ha⟩ := read_bar h (j + 1) hj
    have hi := (ih (by omega)).east hj
    have he := ha.west (by omega)
    rw [show x + 26 * (j + 1) = x + 26 * j + 24 + 2 by omega] at he
    exact (hi.join he).symm ▸ ha

private theorem read_ports {b flip : Bool}
    (h : ∀ j < w, n j → s.Signal r (x + 26 * j + 12) (b ^^ flip)) :
    Reads s r x flip (ports w n b) := by
  intro j hj a ha
  simp only [ports, List.length_map, List.length_range, List.getElem_map, List.getElem_range,
    Option.ite_none_right_eq_some, Option.some.injEq] at hj ha
  exact ha.2 ▸ h j hj ha.1

private theorem port_at (b : Bool) (j : ℕ) (hj : j < w) :
    (ports w n b).getD j none = if n j then some b else none := by
  rw [List.getD_eq_getElem _ _ (show j < (ports w n b).length by simpa [ports] using hj)]
  simp [ports]

private def bus_fill (live : w = 1 → n 0 ∨ d 0) (b : Bool) :
    (bus w n d).Fill (ports w n b) (ports w d b) where
  tile _ j := .bar (decide (0 < j)) (decide (j + 1 < w)) (n j) (d j) b
  shape := by
    simp only [bus]
    intro _ _ j hj
    have hp : 0 < j ∨ j + 1 < w ∨ n j ∨ d j := by
      by_cases he : w = 1
      · rw [show j = 0 by omega]
        exact Or.inr (Or.inr (live he))
      omega
    simp [Stamp.shape, or_assoc, hp]
  horizontal := by
    simp only [bus]
    intro a ha j hj
    simp [Stamp.left, Stamp.right, hj]
  vertical := by simp [bus]
  west := by simp [Stamp.left]
  east := by
    simp only [bus]
    intro a ha hw
    simp [Stamp.right, show ¬w - 1 + 1 < w by omega]
  top := by
    intro j hj
    rw [port_at (w := w) b j hj]
    cases h : n j <;> rfl
  bottom := by
    intro j hj
    rw [port_at (w := w) b j hj]
    cases h : d j <;> rfl

/-- A positive-width bar with prescribed contacts carries one freely chosen bit
at all of them. A bar of width one must have at least one vertical contact. -/
theorem bus_realizes (hw : 0 < w) (live : w = 1 → n 0 ∨ d 0) :
    (bus w n d).Realizes (fun u v => ∃ b, u = ports w n b ∧ v = ports w d b) where
  positive := Nat.zero_lt_one
  lengths := by rintro _ _ ⟨b, rfl, rfl⟩; simp [bus, ports]
  sound := by
    intro s r x h
    obtain ⟨b, hb⟩ := read_bus hw h
    refine ⟨_, _, ⟨b, rfl, rfl⟩, read_ports (fun j hj => ?_), ?_⟩
    · simpa using (hb j hj).top
    · rw [show r + 18 * (bus w n d).height - 1 = r + 17 by dsimp [bus]]
      exact read_ports fun j hj => by simpa using (hb j hj).bottom
  complete := by
    rintro _ _ ⟨b, rfl, rfl⟩
    exact ⟨bus_fill live b⟩

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
