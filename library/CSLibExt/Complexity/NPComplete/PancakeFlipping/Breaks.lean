/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.SortingByReversals
public import MathlibExt.Computability.PancakeFlipping
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Nodup

/-!
# Sorting with the breakpoint budget

Count adjacent pairs whose values differ by something other than one. A final sentinel
participates in this count and stays outside every reversal. At the exact initial budget,
sorting requires each reversal to eliminate a breakpoint. Thus only cuts before neighbors
of the current head can work, and the pair at the cut must be a breakpoint.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

/-- Two values differ by one in either direction. -/
def near (a b : ℕ) : Bool := a + 1 == b || b + 1 == a

/-- The unsigned indicator `SortingByReversals.isGap` on natural-number entries. -/
abbrev bad (a b : ℕ) : ℕ :=
  Cslib.Bioinformatics.Rearrangement.SortingByReversals.isGap a b

/-- The integer gap indicator is zero on neighbors and one otherwise. -/
theorem bad_eq (a b : ℕ) : bad a b = if near a b then 0 else 1 := by
  unfold bad near Cslib.Bioinformatics.Rearrangement.SortingByReversals.isGap
  simp only [Bool.or_eq_true, beq_iff_eq]
  split_ifs <;> omega

/-- The unframed `SortingByReversals.gapCount` on natural-number entries. -/
abbrev gaps (p : List ℕ) : ℕ :=
  Cslib.Bioinformatics.Rearrangement.SortingByReversals.gapCount (p.map Int.ofNat)

/-- Budget for sorting `p`, including its boundary with the fixed sentinel. -/
def budget (p : List ℕ) := gaps (p ++ [p.length + 1])

/-- Use `SortingByReversals.gapCount_append` to expose the boundary contribution
after a nonempty prefix. -/
private theorem gaps_cut {p : List ℕ} (hp : p ≠ []) (y : ℕ) (s : List ℕ) :
    gaps (p ++ y :: s) = gaps p + bad (p.reverse.headD 0) y + gaps (y :: s) := by
  induction p using List.reverseRecOn with
  | nil => contradiction
  | append_singleton u a =>
    unfold gaps bad
    rw [List.map_append (l₁ := u ++ [a]),
      Cslib.Bioinformatics.Rearrangement.SortingByReversals.gapCount_append
        _ _ (by simp) (by simp)]
    simp [Nat.add_right_comm]

/-- By `SortingByReversals.gapCount_reverse`, reversing a nonempty prefix
replaces just the contribution at the cut. -/
theorem gaps_delta {p : List ℕ} (hp : p ≠ []) (y : ℕ) (s : List ℕ) :
    gaps (p.reverse ++ y :: s) + bad (p.reverse.headD 0) y =
      gaps (p ++ y :: s) + bad (p.headD 0) y := by
  rw [gaps_cut (by simpa using hp : p.reverse ≠ []), gaps_cut hp, List.reverse_reverse]
  unfold gaps
  rw [List.map_reverse, Cslib.Bioinformatics.Rearrangement.SortingByReversals.gapCount_reverse]
  omega

private theorem gaps_range (n a : ℕ) : gaps (List.range' a n) = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      rw [List.range'_succ, List.range'_succ]
      change bad a (a + 1) + gaps ((a + 1) :: _) = 0
      rw [← List.range'_succ, ih, bad_eq]
      simp [near]

/-- Sorting flips acting on the word including its last, immovable entry. -/
def Sorts (w : List ℕ) (rs : List ℕ) : Prop :=
  (∀ r ∈ rs, 1 ≤ r ∧ r < w.length) ∧
    rs.foldl (fun s r => flip r s) w = List.range' 1 w.length

/-- There is a sorting sequence within the word's breakpoint count.
Flips must be shorter than the word so the last entry, if any, stays fixed. -/
def Wins (w : List ℕ) : Prop := ∃ rs, rs.length ≤ gaps w ∧ Sorts w rs

private theorem split_prefix {w : List ℕ} {r : ℕ} (hr : 1 ≤ r ∧ r < w.length) :
    ∃ (p : List ℕ) (y : ℕ) (s : List ℕ), p ≠ [] ∧ r = p.length ∧ w = p ++ y :: s := by
  have h := List.take_append_drop r w
  have ht : (w.take r).length = r := by simp [Nat.min_eq_left hr.2.le]
  have hd : (w.drop r).length > 0 := by rw [List.length_drop]; omega
  cases he : w.drop r with
  | nil => simp [he] at hd
  | cons y s =>
    rw [he] at h
    exact ⟨_, y, s, fun hnil => by simp [hnil] at ht; omega, ht.symm, h.symm⟩

private theorem sorts_cons (p : List ℕ) (y : ℕ) (s rs : List ℕ) (hp : p ≠ []) :
    Sorts (p ++ y :: s) (p.length :: rs) ↔ Sorts (p.reverse ++ y :: s) rs := by
  have h : 1 ≤ p.length := List.length_pos_of_ne_nil hp
  simp [Sorts, flip, h]

/-- Any sorting sequence with fixed final entry needs at least the breakpoint count. -/
theorem Sorts.lower {w rs : List ℕ} (h : Sorts w rs) : gaps w ≤ rs.length := by
  induction rs generalizing w with
  | nil =>
    have hw : w = List.range' 1 w.length := h.2
    rw [hw, gaps_range]
    exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨p, y, s, hp, rfl, rfl⟩ := split_prefix (h.1 r (by simp))
    have hl := ih ((sorts_cons p y s rs hp).mp h)
    have hd := gaps_delta hp y s
    rw [List.length_cons]
    simp only [bad_eq] at hd
    split_ifs at hd <;> omega

/-- Reversals preserve the permutation class of a list, even for lengths
outside the legal range, by `List.reverse_perm`. -/
theorem run_perm (p rs : List ℕ) : (rs.foldl (fun x r => flip r x) p).Perm p := by
  induction rs generalizing p with
  | nil => exact List.Perm.refl _
  | cons r rs ih =>
    apply (ih (flip r p)).trans
    unfold flip
    simpa only [List.take_append_drop] using
      (List.reverse_perm (p.take r)).append_right (p.drop r)

/-- A winning word has no repeated entries, since all flips preserve multiplicities. -/
theorem Wins.nodup {w : List ℕ} (hw : Wins w) : w.Nodup := by
  obtain ⟨rs, _, hs⟩ := hw
  apply (run_perm w rs).nodup_iff.mp
  rw [hs.2]
  exact List.nodup_range'

/-- Suppose a nonempty prefix starts next to `y` in value and its last
entry is not a neighbor of `y`. If reversing this prefix immediately
before `y` leaves a winning word, the original word wins as well. -/
theorem Wins.cut {p : List ℕ} {y : ℕ} {s : List ℕ} (hp : p ≠ [])
    (hx : near (p.headD 0) y) (hb : near (p.reverse.headD 0) y = false)
    (hw : Wins (p.reverse ++ y :: s)) : Wins (p ++ y :: s) := by
  obtain ⟨rs, hl, hr⟩ := hw
  refine ⟨p.length :: rs, ?_, (sorts_cons p y s rs hp).mpr hr⟩
  have hd := gaps_delta hp y s
  simp only [bad_eq, hx, hb, Bool.false_eq_true, ↓reduceIte] at hd
  rw [List.length_cons]
  omega

/-- A winning word whose head exceeds one admits a cut of a nonempty
prefix at a breakpoint before a neighbor of the head. Reversing that
prefix leaves another winning word. -/
theorem Wins.next {w : List ℕ} (hw : Wins w) (hx : 1 < w.headD 0) :
    ∃ (p : List ℕ) (y : ℕ) (s : List ℕ), w = p ++ y :: s ∧ p ≠ [] ∧
      near (w.headD 0) y ∧ near (p.reverse.headD 0) y = false ∧ Wins (p.reverse ++ y :: s) := by
  obtain ⟨rs, hl, hr⟩ := hw
  cases rs with
  | nil =>
    have he : w = List.range' 1 w.length := hr.2
    rw [he] at hx
    cases hn : w.length <;> rw [hn] at hx <;> simp [List.range'_succ] at hx
  | cons r rs =>
    obtain ⟨p, y, s, hp, rfl, rfl⟩ := split_prefix (hr.1 r (by simp))
    have hs := (sorts_cons p y s rs hp).mp hr
    have he : (p ++ y :: s).headD 0 = p.headD 0 := by cases p <;> simp_all
    refine ⟨p, y, s, rfl, hp, ?_⟩
    rw [he]
    rw [List.length_cons] at hl
    have hd := gaps_delta hp y s
    have hm := hs.lower
    cases ha : near (p.headD 0) y <;> cases hb : near (p.reverse.headD 0) y <;>
      simp only [bad_eq, ha, hb, Bool.false_eq_true, ↓reduceIte] at hd <;>
      first | omega | exact ⟨rfl, rfl, rs, by omega, hs⟩

/-- A suffix stays fixed if every reversal fits in the original prefix. -/
theorem run_append (p s rs : List ℕ) (h : ∀ r ∈ rs, r ≤ p.length) :
    rs.foldl (fun x r => flip r x) (p ++ s) = rs.foldl (fun x r => flip r x) p ++ s := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r (by simp)
    have he : flip r (p ++ s) = flip r p ++ s := by
      simp [flip, List.take_append_of_le_length hr, List.drop_append_of_le_length hr]
    rw [List.foldl_cons, List.foldl_cons, he, ih]
    intro k hk
    have hl : (flip r p).length = p.length := by simp [flip, Nat.min_eq_left hr, hr]
    rw [hl]
    exact h k (by simp [hk])

/-- At the breakpoint budget, feasibility is equivalent to winning after adjoining
the next value as an immovable last entry. -/
theorem feasible_budget (p : List ℕ) :
    PancakeFlippingFeasible (p, budget p) ↔ Wins (p ++ [p.length + 1]) := by
  unfold PancakeFlippingFeasible Wins Sorts
  apply exists_congr
  intro rs
  simp only [budget, List.length_append, List.length_singleton, Nat.lt_succ_iff]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  rw [run_append _ _ _ (fun r hr => (h r hr).2), List.range'_1_concat, Nat.add_comm 1]
  exact ⟨fun h => by rw [h], List.append_cancel_right⟩

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
