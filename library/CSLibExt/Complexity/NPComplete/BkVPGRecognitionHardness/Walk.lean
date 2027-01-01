/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Common
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max

/-!
# Walks through a chain of regions

Along a walk through regions `0, 1, 2, …` separated by doors `1, 2, …`, positions change only across
one door at a time. Between the first arrivals at regions `r` and `r + 1`, the walk
crosses region `r` from door `r` to door `r + 1` without touching a door in between.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

/- Positions along a walk through a chain of regions `0, 1, 2, …` separated by doors `1, 2, …`
(door `j` lies between regions `j - 1` and `j`): at each index either a region (`Sum.inl r`) or a
door (`Sum.inr j`). -/
def WalkOK (n : ℕ) (pos : ℕ → ℕ ⊕ ℕ) : Prop :=
  ∀ i, i + 1 < n →
    match pos i, pos (i + 1) with
    | .inl r, .inl r' => r = r'
    | .inl r, .inr j => r + 1 = j ∨ r = j
    | .inr j, .inl r => r + 1 = j ∨ r = j
    | .inr j, .inr j' => j = j'

private theorem walk_step_region {n : ℕ} {pos : ℕ → ℕ ⊕ ℕ} (h : WalkOK n pos) {i : ℕ}
    (hi : i + 1 < n)
    {r r' : ℕ} (h1 : pos i = .inl r) (h2 : pos (i + 1) = .inl r') : r = r' := by
  have := h i hi; rw [h1, h2] at this; exact this

private theorem walk_step_door {n : ℕ} {pos : ℕ → ℕ ⊕ ℕ} (h : WalkOK n pos) {i : ℕ} (hi : i + 1 < n)
    {j j' : ℕ} (h1 : pos i = .inr j) (h2 : pos (i + 1) = .inr j') : j = j' := by
  have := h i hi; rw [h1, h2] at this; exact this

private theorem walk_enter {n : ℕ} {pos : ℕ → ℕ ⊕ ℕ} (h : WalkOK n pos) {i : ℕ} (hi : i + 1 < n)
    {r j : ℕ} (h1 : pos i = .inl r) (h2 : pos (i + 1) = .inr j) : r + 1 = j ∨ r = j := by
  have := h i hi; rw [h1, h2] at this; exact this

private theorem walk_leave {n : ℕ} {pos : ℕ → ℕ ⊕ ℕ} (h : WalkOK n pos) {i : ℕ} (hi : i + 1 < n)
    {r j : ℕ} (h1 : pos i = .inr j) (h2 : pos (i + 1) = .inl r) : r + 1 = j ∨ r = j := by
  have := h i hi; rw [h1, h2] at this; exact this

/- The "level" of a position: the region, or for a door the region before it. Along a walk it
changes by at most one per step. -/
def level : ℕ ⊕ ℕ → ℕ
  | .inl r => r
  | .inr j => j - 1

private theorem walk_level {n : ℕ} {pos : ℕ → ℕ ⊕ ℕ} (h : WalkOK n pos)
    (hd : ∀ i < n, ∀ j, pos i = .inr j → 1 ≤ j) {i : ℕ} (hi : i + 1 < n) :
    level (pos (i + 1)) ≤ level (pos i) + 1 := by
  have := h i hi
  have h0 := hd i (by omega)
  have h1 := hd (i + 1) hi
  rcases hp : pos i with r | j <;> rcases hq : pos (i + 1) with r' | j' <;>
    rw [hp, hq] at this <;> simp only [level] <;> simp_all <;> omega

section
variable {n : ℕ} {pos : ℕ → ℕ ⊕ ℕ} (h : WalkOK n pos) (hd : ∀ i < n, ∀ j, pos i = .inr j → 1 ≤ j)
include h hd

/- From a point of level at most `r` to a later one of level at least `r + 1`, there is a first
point of level at least `r + 1`; it is in region `r + 1` and is entered from door `r + 1`. -/
private theorem walk_first_arrival {i0 i1 r : ℕ} (h0 : level (pos i0) ≤ r) (hi : i0 < i1)
    (hn : i1 < n)
    (h1 : r + 1 ≤ level (pos i1)) :
    ∃ T, i0 < T ∧ T ≤ i1 ∧ pos T = .inl (r + 1) ∧ pos (T - 1) = .inr (r + 1) ∧
      ∀ k, i0 ≤ k → k < T → level (pos k) ≤ r := by
  classical
  have hex : ∃ T, i0 < T ∧ T ≤ i1 ∧ r + 1 ≤ level (pos T) := ⟨i1, hi, le_rfl, h1⟩
  obtain ⟨T, ⟨hT0, hT1, hT2⟩, hmin⟩ : ∃ T, (i0 < T ∧ T ≤ i1 ∧ r + 1 ≤ level (pos T)) ∧
      ∀ k < T, ¬(i0 < k ∧ k ≤ i1 ∧ r + 1 ≤ level (pos k)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have before : ∀ k, i0 ≤ k → k < T → level (pos k) ≤ r := by
    intro k hk1 hk2
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk1
    · exact h0
    · by_contra hc
      exact hmin k hk2 ⟨hk1, by omega, by omega⟩
  have hprev := before (T - 1) (by omega) (by omega)
  have hstep := walk_level h hd (i := T - 1) (by omega)
  rw [show T - 1 + 1 = T by omega] at hstep
  have hlev : level (pos T) = r + 1 := by omega
  have hTn : T < n := by omega
  refine ⟨T, hT0, hT1, ?_, ?_, before⟩
  · rcases hp : pos T with r' | j
    · rw [hp] at hlev; simp only [level] at hlev; rw [hlev]
    · exfalso
      rw [hp] at hlev; simp only [level] at hlev
      rcases hq : pos (T - 1) with r'' | j'
      · have := walk_enter h (i := T - 1) (by omega) hq
          (by rw [show T - 1 + 1 = T by omega]; exact hp)
        rw [hq] at hprev; simp only [level] at hprev; omega
      · have := walk_step_door h (i := T - 1) (by omega) hq
          (by rw [show T - 1 + 1 = T by omega]; exact hp)
        rw [hq] at hprev; simp only [level] at hprev; omega
  · have hpT : pos T = .inl (r + 1) := by
      rcases hp : pos T with r' | j
      · rw [hp] at hlev; simp only [level] at hlev; rw [hlev]
      · exfalso
        rw [hp] at hlev; simp only [level] at hlev
        rcases hq : pos (T - 1) with r'' | j'
        · have := walk_enter h (i := T - 1) (by omega) hq
            (by rw [show T - 1 + 1 = T by omega]; exact hp)
          rw [hq] at hprev; simp only [level] at hprev; omega
        · have := walk_step_door h (i := T - 1) (by omega) hq
            (by rw [show T - 1 + 1 = T by omega]; exact hp)
          rw [hq] at hprev; simp only [level] at hprev; omega
    rcases hq : pos (T - 1) with r'' | j'
    · exfalso
      have := walk_step_region h (i := T - 1) (by omega) hq
        (by rw [show T - 1 + 1 = T by omega]; exact hpT)
      rw [hq] at hprev; simp only [level] at hprev; omega
    · have := walk_leave h (i := T - 1) (by omega) hq
        (by rw [show T - 1 + 1 = T by omega]; exact hpT)
      have h' := hd (T - 1) (by omega) j' hq
      rw [hq] at hprev; simp only [level] at hprev
      congr 1; omega

/- **A traverse of region `r ≥ 1`.** If the walk is on door `r` just before `T'`, and on door
`r + 1` just before a later time `T` at level `r + 1`, then in between it crosses region `r` from a
point of door `r` to a point of door `r + 1`. -/
private theorem walk_traverse {T' T r : ℕ} (hr : 1 ≤ r) (hT'T : T' < T) (hTn : T < n)
    (hT'1 : 1 ≤ T')
    (hpT' : pos (T' - 1) = .inr r) (hpT : pos (T - 1) = .inr (r + 1))
      (hlevT : level (pos T) = r + 1) :
    ∃ s e, T' - 1 ≤ s ∧ s + 1 < e ∧ e < T ∧ pos s = .inr r ∧ pos e = .inr (r + 1) ∧
      ∀ k, s < k → k < e → pos k = .inl r := by
  classical
  -- the last point of door `r` before `T`
  obtain ⟨s, ⟨hsT, hs1, hs2⟩, hsmax⟩ : ∃ s, (s < T ∧ (T' - 1 ≤ s ∧ pos s = .inr r)) ∧
      ∀ k, s < k → k < T → pos k ≠ .inr r := by
    set S := (Finset.Ico (T' - 1) T).filter (fun k => pos k = .inr r)
    have hne : S.Nonempty := ⟨T' - 1, by simp [S, hpT']; omega⟩
    have hmem := Finset.max'_mem S hne
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hmem
    refine ⟨S.max' hne, ⟨hmem.1.2, hmem.1.1, hmem.2⟩, fun k hk1 hk2 hk3 => ?_⟩
    have h0 := hmem.1.1
    have := Finset.le_max' S k
      (by simp only [S, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨le_of_lt (lt_of_le_of_lt h0 hk1), hk2⟩, hk3⟩)
    omega
  have hsT1 : s < T - 1 := by
    rcases Nat.lt_or_ge s (T - 1) with h1 | h1
    · exact h1
    · exfalso; have : s = T - 1 := by omega
      rw [this, hpT] at hs2; simp at hs2
  -- the first point of door `r + 1` after `s`
  have hex2 : ∃ e, s < e ∧ e ≤ T - 1 ∧ pos e = .inr (r + 1) := ⟨T - 1, hsT1, le_rfl, hpT⟩
  obtain ⟨e, ⟨he1, he2, he3⟩, hemin⟩ : ∃ e, (s < e ∧ e ≤ T - 1 ∧ pos e = .inr (r + 1)) ∧
      ∀ k < e, ¬(s < k ∧ k ≤ T - 1 ∧ pos k = .inr (r + 1)) :=
    ⟨Nat.find hex2, Nat.find_spec hex2, fun k hk => Nat.find_min hex2 hk⟩
  -- the point after `s` is in region `r`
  have hnext : pos (s + 1) = .inl r := by
    rcases hq : pos (s + 1) with r'' | j
    · have := walk_leave h (i := s) (by omega) hs2 hq
      rcases this with h1 | h1
      · exfalso
        -- the walk would come back to door `r` before `T`
        obtain ⟨T'', h1', h2', -, h4', -⟩ := walk_first_arrival h hd (i0 := s + 1) (i1 := T)
          (r := r - 1) (by rw [hq]; simp [level]; omega) (by omega) hTn (by rw [hlevT]; omega)
        have hr' : r - 1 + 1 = r := by omega
        rw [hr'] at h4'
        exact hsmax (T'' - 1) (by omega) (by omega) h4'
      · rw [h1]
    · exfalso
      have := walk_step_door h (i := s) (by omega) hs2 hq
      subst this
      exact hsmax (s + 1) (by omega) (by omega) hq
  refine ⟨s, e, hs1, ?_, by omega, hs2, he3, ?_⟩
  · rcases Nat.lt_or_ge (s + 1) e with h1 | h1
    · exact h1
    · exfalso; have : e = s + 1 := by omega
      rw [this, hnext] at he3; simp at he3
  · intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le (show s + 1 ≤ k + 1 by omega) with h1 | h1
      · rw [← h1]; exact hnext
      · have hk := ih (by omega) (by omega)
        rcases hq : pos (k + 1) with r'' | j
        · rw [walk_step_region h (i := k) (by omega) hk hq]
        · exfalso
          have := walk_enter h (i := k) (by omega) hk hq
          rcases this with h2 | h2
          · subst h2; exact hemin (k + 1) hk2 ⟨by omega, by omega, hq⟩
          · subst h2; exact hsmax (k + 1) (by omega) (by omega) hq

/- **The traverse of a level on the way up.** Let `r ≥ 1`. Between a point below level `r` and a
later point above it, the walk crosses region `r` from door `r` to door `r + 1`, and every later
point above level `r` comes after that crossing. -/
private theorem walk_traverse_up {i0 i1 r : ℕ} (hr : 1 ≤ r) (h0 : level (pos i0) < r) (hi : i0 < i1)
    (hn : i1 < n) (h1 : r + 1 ≤ level (pos i1)) :
    ∃ s e, i0 ≤ s ∧ s + 1 < e ∧ e < n ∧ pos s = .inr r ∧ pos e = .inr (r + 1) ∧
      (∀ k, s < k → k < e → pos k = .inl r) ∧
      ∀ j, i0 ≤ j → j < n → r + 1 ≤ level (pos j) → e < j := by
  obtain ⟨T', hT'0, hT'1, hpT', hpT'1, hbT'⟩ := walk_first_arrival h hd (i0 := i0) (i1 := i1)
    (r := r - 1) (by omega) hi hn (by omega)
  obtain ⟨T, hT0, hT1, hpT, hpT1, hbT⟩ := walk_first_arrival h hd (i0 := i0) (i1 := i1)
    (r := r) (by omega) hi hn h1
  have hr' : r - 1 + 1 = r := by omega
  rw [hr'] at hpT' hpT'1
  have hTT : T' < T := by
    rcases Nat.lt_or_ge T' T with h' | h'
    · exact h'
    · exfalso
      rcases Nat.eq_or_lt_of_le h' with h'' | h''
      · subst h''; rw [hpT] at hpT'; simp at hpT'
      · have := hbT' T (by omega) h''
        rw [hpT] at this; simp [level] at this; omega
  obtain ⟨s, e, hs1, hs2, hs3, hs4, hs5, hs6⟩ := walk_traverse h hd hr hTT (by omega) (by omega)
    hpT'1 hpT1 (by rw [hpT]; rfl)
  refine ⟨s, e, by omega, hs2, by omega, hs4, hs5, hs6, fun j hj1 hj2 hj3 => ?_⟩
  by_contra hno
  have := hbT j hj1 (by omega)
  omega

/- **An ascent through the rooms.** From a point at level at most `1` to a later point at level at
least `2 k + 3`, the walk crosses each room level `2 t + 2` (`t ≤ k`) from its lower door to its
upper door, the crossings come in order, and every point at level at least `2 k + 3` after the start
comes after the last crossing. -/
theorem walk_ascent {i0 i1 k : ℕ} (h0 : level (pos i0) ≤ 1) (hi : i0 < i1) (hn : i1 < n)
    (h1 : 2 * k + 3 ≤ level (pos i1)) :
    ∃ a b : ℕ → ℕ, (∀ t ≤ k, i0 ≤ a t ∧ a t + 1 < b t ∧ b t < n ∧ pos (a t) = .inr (2 * t + 2) ∧
      pos (b t) = .inr (2 * t + 3) ∧ ∀ i, a t < i → i < b t → pos i = .inl (2 * t + 2)) ∧
      (∀ t < k, b t < a (t + 1)) ∧
      ∀ j, i0 ≤ j → j < n → 2 * k + 3 ≤ level (pos j) → b k < j := by
  have tr : ∀ t, ∃ s e, t ≤ k → i0 ≤ s ∧ s + 1 < e ∧ e < n ∧ pos s = .inr (2 * t + 2) ∧
      pos e = .inr (2 * t + 3) ∧ (∀ i, s < i → i < e → pos i = .inl (2 * t + 2)) ∧
      ∀ j, i0 ≤ j → j < n → 2 * t + 3 ≤ level (pos j) → e < j := by
    intro t
    by_cases ht : t ≤ k
    · obtain ⟨s, e, h⟩ := walk_traverse_up h hd (r := 2 * t + 2) (by omega) (by omega) hi hn
        (by omega)
      exact ⟨s, e, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h ht⟩
  choose a b hab using tr
  refine ⟨a, b, fun t ht => ?_, fun t ht => ?_, fun j hj1 hj2 hj3 => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hab t ht
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨-, -, -, -, -, -, h7⟩ := hab t (by omega)
    obtain ⟨h1', h2', h3', h4', -⟩ := hab (t + 1) (by omega)
    refine h7 (a (t + 1)) h1' (by omega) ?_
    rw [h4']; simp [level]; omega
  · exact (hab k le_rfl).2.2.2.2.2.2 j hj1 hj2 hj3

end

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
