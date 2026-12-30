/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Layout

/-!
# A selection of rows solves the board of a matrix

If a selection of the rows of a matrix `M`, exactly one of the rows `2 * k` and `2 * k + 1` for
each `k < n`, meets every column in a true entry, then the board of `M` with `2 * n` rows and `m`
columns has a solution with rectangular galaxies (`feasible_of_rows`). The wire of a row carries
the value of the row, and the line of a column changes its state in the tile of a selected row
with a true entry.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Internal

/-- The centres joining the free cells above and below them in the column on the left. -/
private def lbit : ℕ → Bool → Bool
  | 5, v => !v
  | 7, v => v
  | 9, v => !v
  | 11, v => v
  | _, _ => false

/-- The centres joining the free cells above and below them in the column on the right. -/
private def rbit : ℕ → Bool → Bool
  | 5, v => v
  | 7, v => !v
  | 9, v => v
  | 11, v => !v
  | _, _ => false

private theorem lbit_true : ∀ e < 16, ∀ v, lbit e v = true → e = 5 ∨ e = 7 ∨ e = 9 ∨ e = 11 := by
  decide

private theorem rbit_true : ∀ e < 16, ∀ v, rbit e v = true → e = 5 ∨ e = 7 ∨ e = 9 ∨ e = 11 := by
  decide

variable {M : ℕ → ℕ → Bool} {n m : ℕ} (t : ℕ → Bool) (s : ℕ → ℕ)

/-- The centres joining the free cells on their left and on their right. -/
private def px (M : ℕ → ℕ → Bool) (N m : ℕ) (r c : ℕ) : Bool :=
  if r < 8 * N then
    if 1 ≤ c ∧ c ≤ 12 * m then
      across (t (r / 8)) (decide (s ((c - 1) / 12) < r / 8))
        (decide (s ((c - 1) / 12) < r / 8 + 1)) (M (r / 8) ((c - 1) / 12)) (r % 8) ((c - 1) % 12)
    else if c = 12 * m + 1 then (r % 8 == 4 && t (r / 8))
    else if c = 12 * m + 3 then (r % 8 == 4 && !t (r / 8))
    else false
  else false

/-- The centres joining the free cells above and below them. -/
private def py (N m : ℕ) (r c : ℕ) : Bool :=
  if r < 8 * N then
    if 1 ≤ c ∧ c ≤ 12 * m then
      down (t (r / 8)) (decide (s ((c - 1) / 12) < r / 8))
        (decide (s ((c - 1) / 12) < r / 8 + 1)) (r % 8) ((c - 1) % 12)
    else if c = 0 then lbit (r % 16) (t (2 * (r / 16)))
    else if c = 12 * m + 4 then rbit (r % 16) (t (2 * (r / 16)))
    else false
  else decide (r = 8 * N ∧ 1 ≤ c ∧ c ≤ 12 * m ∧ ((c - 1) % 12 = 2 ∨ (c - 1) % 12 = 8))

variable {t s}

private theorem px_tile {N i j a b : ℕ} (hi : i < N) (hj : j < m) (ha : a < 8) (hb : b ≤ 12) :
    px t s M N m (8 * i + a) (12 * j + 1 + b) =
      across (t i) (decide (s j < i)) (decide (s j < i + 1)) (M i j) a b := by
  rcases Nat.lt_or_ge b 12 with hb' | hb'
  · rw [px, ite_eq_left (by omega), ite_eq_left (by omega), show (8 * i + a) / 8 = i by omega,
      show (12 * j + 1 + b - 1) / 12 = j by omega, show (8 * i + a) % 8 = a by omega,
      show (12 * j + 1 + b - 1) % 12 = b by omega]
  · obtain rfl : b = 12 := by omega
    rw [across_twelve _ _ _ _ a ha]
    by_cases hj' : j + 1 < m
    · rw [px, ite_eq_left (by omega), ite_eq_left (by omega), show (8 * i + a) / 8 = i by omega,
        show (12 * j + 1 + 12 - 1) / 12 = j + 1 by omega, show (8 * i + a) % 8 = a by omega,
        show (12 * j + 1 + 12 - 1) % 12 = 0 by omega, across_zero _ _ _ _ a ha]
    · rw [px, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show (8 * i + a) / 8 = i by omega, show (8 * i + a) % 8 = a by omega]

private theorem py_tile {N i j a b : ℕ} (hi : i < N) (hj : j < m) (ha : a ≤ 8) (hb : b < 12)
    (hsj : s j < N) :
    py t s N m (8 * i + a) (12 * j + 1 + b) =
      down (t i) (decide (s j < i)) (decide (s j < i + 1)) a b := by
  rcases Nat.lt_or_ge a 8 with ha' | ha'
  · rw [py, ite_eq_left (by omega), ite_eq_left (by omega), show (8 * i + a) / 8 = i by omega,
      show (12 * j + 1 + b - 1) / 12 = j by omega, show (8 * i + a) % 8 = a by omega,
      show (12 * j + 1 + b - 1) % 12 = b by omega]
  · obtain rfl : a = 8 := by omega
    rw [down_eight _ _ _ b hb]
    by_cases hi' : i + 1 < N
    · rw [py, ite_eq_left (by omega), ite_eq_left (by omega), show (8 * i + 8) / 8 = i + 1 by omega,
        show (12 * j + 1 + b - 1) / 12 = j by omega, show (8 * i + 8) % 8 = 0 by omega,
        show (12 * j + 1 + b - 1) % 12 = b by omega, down_zero _ _ _ b hb]
    · have e : (8 * i + 8 = 8 * N ∧ 1 ≤ 12 * j + 1 + b ∧ 12 * j + 1 + b ≤ 12 * m ∧
          ((12 * j + 1 + b - 1) % 12 = 2 ∨ (12 * j + 1 + b - 1) % 12 = 8)) ↔ (b = 2 ∨ b = 8) := by
        omega
      rw [py, ite_eq_right (by omega)]
      by_cases hb₂ : b = 2 ∨ b = 8
      · have : s j < i + 1 := by omega
        rw [decide_eq_true (e.2 hb₂)]
        simp [hb₂, this]
      · have h₁ : (b == 2 || b == 8) = false := by simpa using hb₂
        rw [decide_eq_false (fun h => hb₂ (e.1 h)), h₁, Bool.false_and]

private theorem px_cases {N r c : ℕ} (h : px t s M N m r c = true) :
    (∃ i j a b, i < N ∧ j < m ∧ a < 8 ∧ b < 12 ∧ r = 8 * i + a ∧ c = 12 * j + 1 + b ∧
      across (t i) (decide (s j < i)) (decide (s j < i + 1)) (M i j) a b = true) ∨
    (r < 8 * N ∧ c = 12 * m + 1 ∧ r % 8 = 4 ∧ t (r / 8) = true) ∨
    (r < 8 * N ∧ c = 12 * m + 3 ∧ r % 8 = 4 ∧ t (r / 8) = false) := by
  unfold px at h
  by_cases h₁ : r < 8 * N
  · rw [ite_eq_left h₁] at h
    by_cases h₂ : 1 ≤ c ∧ c ≤ 12 * m
    · rw [ite_eq_left h₂] at h
      exact .inl ⟨r / 8, (c - 1) / 12, r % 8, (c - 1) % 12, by omega, by omega, by omega,
        by omega, by omega, by omega, h⟩
    rw [ite_eq_right h₂] at h
    by_cases h₃ : c = 12 * m + 1
    · rw [ite_eq_left h₃] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .inr (.inl ⟨h₁, h₃, h.1, h.2⟩)
    rw [ite_eq_right h₃] at h
    by_cases h₄ : c = 12 * m + 3
    · rw [ite_eq_left h₄] at h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      exact .inr (.inr ⟨h₁, h₄, h.1, h.2⟩)
    rw [ite_eq_right h₄] at h
    cases h
  · rw [ite_eq_right h₁] at h
    cases h

private theorem py_cases {N r c : ℕ} (h : py t s N m r c = true) :
    (∃ i j a b, i < N ∧ j < m ∧ a < 8 ∧ b < 12 ∧ r = 8 * i + a ∧ c = 12 * j + 1 + b ∧
      down (t i) (decide (s j < i)) (decide (s j < i + 1)) a b = true) ∨
    (r < 8 * N ∧ c = 0 ∧ lbit (r % 16) (t (2 * (r / 16))) = true) ∨
    (r < 8 * N ∧ c = 12 * m + 4 ∧ rbit (r % 16) (t (2 * (r / 16))) = true) ∨
    (r = 8 * N ∧ 1 ≤ c ∧ c ≤ 12 * m ∧ ((c - 1) % 12 = 2 ∨ (c - 1) % 12 = 8)) := by
  unfold py at h
  by_cases h₁ : r < 8 * N
  · rw [ite_eq_left h₁] at h
    by_cases h₂ : 1 ≤ c ∧ c ≤ 12 * m
    · rw [ite_eq_left h₂] at h
      exact .inl ⟨r / 8, (c - 1) / 12, r % 8, (c - 1) % 12, by omega, by omega, by omega,
        by omega, by omega, by omega, h⟩
    rw [ite_eq_right h₂] at h
    by_cases h₃ : c = 0
    · rw [ite_eq_left h₃] at h
      exact .inr (.inl ⟨h₁, h₃, h⟩)
    rw [ite_eq_right h₃] at h
    by_cases h₄ : c = 12 * m + 4
    · rw [ite_eq_left h₄] at h
      exact .inr (.inr (.inl ⟨h₁, h₄, h⟩))
    rw [ite_eq_right h₄] at h
    cases h
  · rw [ite_eq_right h₁] at h
    exact .inr (.inr (.inr (of_decide_eq_true h)))

private theorem px_zero {N r : ℕ} : px t s M N m r 0 = false := by
  unfold px
  by_cases hr : r < 8 * N
  · rw [ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right hr]

private theorem px_one {N r : ℕ} (hr : r < 8 * N) :
    px t s M N m r 1 = (r % 8 == 4 && t (r / 8)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [px, ite_eq_left hr, ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [show r = 8 * (r / 8) + r % 8 by omega, show 1 = 12 * 0 + 1 + 0 by omega,
      px_tile (by omega) hm (by omega) (by omega), across_zero _ _ _ _ _ (by omega)]
    simp only [show (8 * (r / 8) + r % 8) % 8 = r % 8 by omega,
      show (8 * (r / 8) + r % 8) / 8 = r / 8 by omega]

private theorem px_end {N r : ℕ} (hr : r < 8 * N) :
    px t s M N m r (12 * m + 1) = (r % 8 == 4 && t (r / 8)) ∧
      px t s M N m r (12 * m + 3) = (r % 8 == 4 && !t (r / 8)) ∧
      px t s M N m r (12 * m + 5) = false := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold px <;> split_ifs <;> first | rfl | omega

private theorem py_left {N r : ℕ} (hr : r < 8 * N) :
    py t s N m r 0 = lbit (r % 16) (t (2 * (r / 16))) := by
  rw [py, ite_eq_left hr, ite_eq_right (by omega), ite_eq_left rfl]

private theorem py_right {N r : ℕ} (hr : r < 8 * N) :
    py t s N m r (12 * m + 4) = rbit (r % 16) (t (2 * (r / 16))) := by
  rw [py, ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private theorem py_end {N r : ℕ} (hr : r < 8 * N) : py t s N m r (12 * m + 2) = false := by
  rw [py, ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

private theorem py_low {N r c : ℕ} (hr : 8 * N ≤ r) :
    py t s N m r c = decide (r = 8 * N ∧ 1 ≤ c ∧ c ≤ 12 * m ∧
      ((c - 1) % 12 = 2 ∨ (c - 1) % 12 = 8)) := by
  rw [py, ite_eq_right (by omega)]

/-- **A selection of rows solves the board.** If `t` selects exactly one of the rows `2 * k` and
`2 * k + 1` for each `k < n`, and every column `j < m` has a true entry of `M` in a selected row,
then the board of `M` with `2 * n` rows and `m` columns has a solution with rectangular
galaxies. -/
theorem feasible_of_rows (t : ℕ → Bool) (ht : ∀ k < n, t (2 * k + 1) = !t (2 * k))
    (hs : ∀ j < m, ∃ i < 2 * n, M i j = true ∧ t i = true) :
    RectangularSpiralGalaxiesFeasible
      (puzzle (8 * (2 * n) + 2) (12 * m + 5) (free M (2 * n) m)) := by
  choose! s hs using hs
  have hl : ∀ {i j}, j < m →
      legal (t i) (decide (s j < i)) (decide (s j < i + 1)) (M i j) = true := by
    intro i j hj
    obtain ⟨-, h₁, h₂⟩ := hs j hj
    by_cases h₃ : s j < i
    · simp [legal, h₃, show s j < i + 1 by omega]
    · by_cases h₄ : s j = i
      · subst h₄
        simp [legal, h₁, h₂]
      · simp [legal, h₃, show ¬ s j < i + 1 by omega]
  have hsN : ∀ j < m, s j < 2 * n := fun j hj => (hs j hj).1
  refine feasible_of_pairing (fun r c hf => free_bounds hf) (x := px t s M (2 * n) m)
    (y := py t s (2 * n) m) ⟨?_, ?_, ?_, ?_⟩
  · -- a centre joining two cells on its left and on its right
    intro r c h
    rcases px_cases h with ⟨i, j, a, b, hi, hj, ha, hb, rfl, rfl, hx⟩ | ⟨h₁, rfl, h₂, -⟩ |
      ⟨h₁, rfl, h₂, -⟩
    · have tr := tile_row _ _ _ _ (hl hj) a ha b hb hx
      by_cases hb₀ : b = 0
      · rw [ite_eq_left hb₀] at tr
        subst hb₀ tr
        refine ⟨by omega, ?_, ?_⟩
        · rcases Nat.eq_zero_or_pos j with rfl | hj₀
          · rw [show 12 * 0 + 1 + 0 - 1 = 0 by omega, free_left (by omega), strip]
            exact decide_eq_true (by omega)
          · rw [show 12 * j + 1 + 0 - 1 = 12 * (j - 1) + 1 + 11 by omega,
              free_tile hi (by omega) (by omega) (by omega)]
            exact (tile_ports _).2.1
        · rw [show 12 * j + 1 + 0 + 1 = 12 * j + 1 + 1 by omega,
            free_tile hi hj (by omega) (by omega)]
          exact (tile_ports _).1
      · rw [ite_eq_right hb₀] at tr
        obtain ⟨h₁, h₂⟩ := tr
        have := tile_bounds _ a ha (b + 1) (by omega) h₂
        refine ⟨by omega, ?_, ?_⟩
        · rwa [show 12 * j + 1 + b - 1 = 12 * j + 1 + (b - 1) by omega,
            free_tile hi hj ha (by omega)]
        · rwa [show 12 * j + 1 + b + 1 = 12 * j + 1 + (b + 1) by omega,
            free_tile hi hj ha (by omega)]
    · refine ⟨by omega, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos m with hm | hm
        · rw [show 12 * m + 1 - 1 = 0 by omega, free_left h₁, strip]
          exact decide_eq_true (by omega)
        · rw [show r = 8 * (r / 8) + 4 by omega,
            show 12 * m + 1 - 1 = 12 * (m - 1) + 1 + 11 by omega,
            free_tile (by omega) (by omega) (by omega) (by omega)]
          exact (tile_ports _).2.1
      · rw [show 12 * m + 1 + 1 = 12 * m + 2 by omega, free_end h₁]
        exact decide_eq_true h₂
    · refine ⟨by omega, ?_, ?_⟩
      · rw [show 12 * m + 3 - 1 = 12 * m + 2 by omega, free_end h₁]
        exact decide_eq_true h₂
      · rw [show 12 * m + 3 + 1 = 12 * m + 4 by omega, free_right h₁, strip]
        exact decide_eq_true (by omega)
  · -- a centre joining two cells above and below it
    intro r c h
    rcases py_cases h with ⟨i, j, a, b, hi, hj, ha, hb, rfl, rfl, hy⟩ | ⟨h₁, rfl, h₂⟩ |
      ⟨h₁, rfl, h₂⟩ | ⟨rfl, h₁, h₂, h₃⟩
    · rcases Nat.eq_zero_or_pos a with rfl | ha₀
      · obtain ⟨h₁, h₂⟩ := tile_top _ _ _ b hb hy
        have hi₀ : 1 ≤ i := by
          have := of_decide_eq_true h₁
          omega
        refine ⟨by omega, ?_, ?_⟩
        · rw [show 8 * i + 0 - 1 = 8 * (i - 1) + 7 by omega,
            free_tile (by omega) hj (by omega) hb]
          rcases h₂ with rfl | rfl
          · exact (tile_ports _).2.2.2.2.1
          · exact (tile_ports _).2.2.2.2.2
        · rw [show 8 * i + 0 + 1 = 8 * i + 1 by omega, free_tile hi hj (by omega) hb]
          rcases h₂ with rfl | rfl
          · exact (tile_ports _).2.2.1
          · exact (tile_ports _).2.2.2.1
      · obtain ⟨h₁, h₂⟩ := tile_col _ _ _ _ (hl hj) a ha b hb ha₀ hy
        have := tile_lt h₂
        refine ⟨by omega, ?_, ?_⟩
        · rwa [show 8 * i + a - 1 = 8 * i + (a - 1) by omega, free_tile hi hj (by omega) hb]
        · rwa [show 8 * i + a + 1 = 8 * i + (a + 1) by omega, free_tile hi hj (by omega) hb]
    · have := lbit_true _ (Nat.mod_lt _ (by omega)) _ h₂
      refine ⟨by omega, ?_, ?_⟩
      · rw [free_left (by omega), strip]
        exact decide_eq_true (by omega)
      · rw [free_left (by omega), strip]
        exact decide_eq_true (by omega)
    · have := rbit_true _ (Nat.mod_lt _ (by omega)) _ h₂
      refine ⟨by omega, ?_, ?_⟩
      · rw [free_right (by omega), strip]
        exact decide_eq_true (by omega)
      · rw [free_right (by omega), strip]
        exact decide_eq_true (by omega)
    · have hn : 0 < n := by
        have := hsN ((c - 1) / 12) (by omega)
        omega
      refine ⟨by omega, ?_, ?_⟩
      · rw [show 8 * (2 * n) - 1 = 8 * (2 * n - 1) + 7 by omega,
          show c = 12 * ((c - 1) / 12) + 1 + (c - 1) % 12 by omega,
          free_tile (by omega) (by omega) (by omega) (by omega)]
        rcases h₃ with h₃ | h₃ <;> rw [h₃]
        · exact (tile_ports _).2.2.2.2.1
        · exact (tile_ports _).2.2.2.2.2
      · rw [free_low (by omega)]
        exact decide_eq_true (by omega)
  · -- no centre joins cells in both directions
    intro r c h₁ h₂
    rcases px_cases h₁ with ⟨i, j, a, b, hi, hj, ha, hb, rfl, rfl, hx⟩ | ⟨h₃, rfl, -⟩ |
      ⟨h₃, rfl, -⟩
    · rcases py_cases h₂ with ⟨i', j', a', b', -, -, ha', hb', h₃, h₄, hy⟩ | ⟨-, h₃, -⟩ |
        ⟨-, h₃, -⟩ | ⟨h₃, -⟩
      · obtain rfl : i = i' := by omega
        obtain rfl : a = a' := by omega
        obtain rfl : j = j' := by omega
        obtain rfl : b = b' := by omega
        exact tile_apart _ _ _ _ (hl hj) a ha b hb hx hy
      · omega
      · omega
      · omega
    · rcases py_cases h₂ with ⟨i', j', a', b', -, hj', -, hb', -, h₄, -⟩ | ⟨-, h₄, -⟩ | ⟨-, h₄, -⟩ |
        ⟨h₄, -⟩ <;> omega
    · rcases py_cases h₂ with ⟨i', j', a', b', -, hj', -, hb', -, h₄, -⟩ | ⟨-, h₄, -⟩ | ⟨-, h₄, -⟩ |
        ⟨h₄, -⟩ <;> omega
  · -- every free cell is in exactly one pair
    intro r c h
    rcases free_cases h with ⟨h₁, rfl, h₂⟩ | ⟨i, j, a, b, hi, hj, ha, hb, rfl, rfl, h₂⟩ |
      ⟨h₁, rfl, h₂⟩ | ⟨h₁, rfl, h₂⟩ | ⟨rfl, h₁, h₂, h₃⟩
    · -- the column on the left
      have h₂ := of_decide_eq_true h₂
      obtain ⟨k, e, rfl, hk, he⟩ : ∃ k e, r = 16 * k + e ∧ k < n ∧
          (e = 4 ∨ e = 6 ∨ e = 8 ∨ e = 10 ∨ e = 12) :=
        ⟨r / 16, r % 16, by omega, by omega, by omega⟩
      rw [Nat.zero_sub, px_zero, Nat.zero_add, px_one h₁, py_left (by omega), py_left (by omega)]
      have htk := ht k hk
      rcases he with rfl | rfl | rfl | rfl | rfl
      · rw [show (16 * k + 4) % 8 = 4 by omega, show (16 * k + 4) / 8 = 2 * k by omega,
          show (16 * k + 4 - 1) % 16 = 3 by omega, show (16 * k + 4 + 1) % 16 = 5 by omega,
          show (16 * k + 4 + 1) / 16 = k by omega]
        cases t (2 * k) <;> rfl
      · rw [show (16 * k + 6) % 8 = 6 by omega, show (16 * k + 6 - 1) % 16 = 5 by omega,
          show (16 * k + 6 + 1) % 16 = 7 by omega, show (16 * k + 6 - 1) / 16 = k by omega,
          show (16 * k + 6 + 1) / 16 = k by omega]
        cases t (2 * k) <;> rfl
      · rw [show (16 * k + 8) % 8 = 0 by omega, show (16 * k + 8 - 1) % 16 = 7 by omega,
          show (16 * k + 8 + 1) % 16 = 9 by omega, show (16 * k + 8 - 1) / 16 = k by omega,
          show (16 * k + 8 + 1) / 16 = k by omega]
        cases t (2 * k) <;> rfl
      · rw [show (16 * k + 10) % 8 = 2 by omega, show (16 * k + 10 - 1) % 16 = 9 by omega,
          show (16 * k + 10 + 1) % 16 = 11 by omega, show (16 * k + 10 - 1) / 16 = k by omega,
          show (16 * k + 10 + 1) / 16 = k by omega]
        cases t (2 * k) <;> rfl
      · rw [show (16 * k + 12) % 8 = 4 by omega, show (16 * k + 12) / 8 = 2 * k + 1 by omega,
          show (16 * k + 12 - 1) % 16 = 11 by omega, show (16 * k + 12 + 1) % 16 = 13 by omega,
          show (16 * k + 12 - 1) / 16 = k by omega, htk]
        cases t (2 * k) <;> rfl
    · -- a cell of a tile
      obtain ⟨h₃, h₄, -, -⟩ := tile_bounds _ a ha b (by omega) h₂
      rw [show 12 * j + 1 + b - 1 = 12 * j + 1 + (b - 1) by omega,
        show 12 * j + 1 + b + 1 = 12 * j + 1 + (b + 1) by omega,
        show 8 * i + a - 1 = 8 * i + (a - 1) by omega,
        show 8 * i + a + 1 = 8 * i + (a + 1) by omega,
        px_tile hi hj ha (by omega), px_tile hi hj ha (by omega),
        py_tile hi hj (by omega) hb (hsN j hj), py_tile hi hj (by omega) hb (hsN j hj)]
      exact tile_cover _ _ _ _ (hl hj) a ha b hb h₂
    · -- the cell at the end of a wire
      rw [show 12 * m + 2 - 1 = 12 * m + 1 by omega, show 12 * m + 2 + 1 = 12 * m + 3 by omega,
        (px_end h₁).1, (px_end h₁).2.1, py_end (by omega), py_end (by omega)]
      simp only [h₂, beq_self_eq_true, Bool.true_and, Bool.toNat_false, Nat.add_zero]
      cases t (r / 8) <;> rfl
    · -- the column on the right
      have h₂ := of_decide_eq_true h₂
      obtain ⟨k, e, rfl, hk, he⟩ : ∃ k e, r = 16 * k + e ∧ k < n ∧
          (e = 4 ∨ e = 6 ∨ e = 8 ∨ e = 10 ∨ e = 12) :=
        ⟨r / 16, r % 16, by omega, by omega, by omega⟩
      rw [show 12 * m + 4 - 1 = 12 * m + 3 by omega, show 12 * m + 4 + 1 = 12 * m + 5 by omega,
        (px_end h₁).2.1, (px_end h₁).2.2, py_right (by omega), py_right (by omega)]
      have htk := ht k hk
      rcases he with rfl | rfl | rfl | rfl | rfl
      · rw [show (16 * k + 4) % 8 = 4 by omega, show (16 * k + 4) / 8 = 2 * k by omega,
          show (16 * k + 4 - 1) % 16 = 3 by omega, show (16 * k + 4 + 1) % 16 = 5 by omega,
          show (16 * k + 4 + 1) / 16 = k by omega]
        cases t (2 * k) <;> rfl
      · rw [show (16 * k + 6) % 8 = 6 by omega, show (16 * k + 6 - 1) % 16 = 5 by omega,
          show (16 * k + 6 + 1) % 16 = 7 by omega, show (16 * k + 6 - 1) / 16 = k by omega,
          show (16 * k + 6 + 1) / 16 = k by omega]
        cases t (2 * k) <;> rfl
      · rw [show (16 * k + 8) % 8 = 0 by omega, show (16 * k + 8 - 1) % 16 = 7 by omega,
          show (16 * k + 8 + 1) % 16 = 9 by omega, show (16 * k + 8 - 1) / 16 = k by omega,
          show (16 * k + 8 + 1) / 16 = k by omega]
        cases t (2 * k) <;> rfl
      · rw [show (16 * k + 10) % 8 = 2 by omega, show (16 * k + 10 - 1) % 16 = 9 by omega,
          show (16 * k + 10 + 1) % 16 = 11 by omega, show (16 * k + 10 - 1) / 16 = k by omega,
          show (16 * k + 10 + 1) / 16 = k by omega]
        cases t (2 * k) <;> rfl
      · rw [show (16 * k + 12) % 8 = 4 by omega, show (16 * k + 12) / 8 = 2 * k + 1 by omega,
          show (16 * k + 12 - 1) % 16 = 11 by omega, show (16 * k + 12 + 1) % 16 = 13 by omega,
          show (16 * k + 12 - 1) / 16 = k by omega, htk]
        cases t (2 * k) <;> rfl
    · -- the cell at the end of a line
      have hr : ∀ c', px t s M (2 * n) m (8 * (2 * n) + 1) c' = false := fun c' => by
        unfold px
        rw [ite_eq_right (by omega)]
      rw [hr, hr, show 8 * (2 * n) + 1 - 1 = 8 * (2 * n) by omega, py_low le_rfl,
        py_low (by omega), decide_eq_true (by omega), decide_eq_false (by omega)]
      rfl

end MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Internal
