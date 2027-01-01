/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Pairing
public import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Tile

/-!
# The board of a Boolean matrix

For a Boolean matrix `M` with `N` rows and `m` columns, `free M N m` marks the free cells of a
board of `8 * N + 2` rows and `12 * m + 5` columns of cells. Tile `(i, j)`, with `i < N` and
`j < m`, is made of the cells `(8 * i + a, 12 * j + 1 + b)` with `a < 8` and `b < 12`, and its free
cells are those of `tile (M i j)`. The wires of the rows `2 * k` and `2 * k + 1` are joined by a
column of free cells at each end of the board (`strip`), the one on the right through a free cell
at the end of each wire, and the lines of the columns end in a free cell below the last row of
tiles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Internal

/-- The free cells of a column joining the wires of the rows `2 * k` and `2 * k + 1`. -/
def strip (r : ℕ) : Bool := decide (r % 2 = 0 ∧ 4 ≤ r % 16 ∧ r % 16 ≤ 12)

/-- The free cells of the board of the matrix `M` with `N` rows and `m` columns. -/
def free (M : ℕ → ℕ → Bool) (N m r c : ℕ) : Bool :=
  if r < 8 * N then
    if c = 0 then strip r
    else if c ≤ 12 * m then tile (M (r / 8) ((c - 1) / 12)) (r % 8) ((c - 1) % 12)
    else if c = 12 * m + 2 then decide (r % 8 = 4)
    else if c = 12 * m + 4 then strip r
    else false
  else decide (r = 8 * N + 1 ∧ 1 ≤ c ∧ c ≤ 12 * m ∧ ((c - 1) % 12 = 2 ∨ (c - 1) % 12 = 8))

variable {M : ℕ → ℕ → Bool} {N m : ℕ}

theorem free_tile {i j a b : ℕ} (hi : i < N) (hj : j < m) (ha : a < 8) (hb : b < 12) :
    free M N m (8 * i + a) (12 * j + 1 + b) = tile (M i j) a b := by
  rw [free, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (8 * i + a) / 8 = i by omega, show (12 * j + 1 + b - 1) / 12 = j by omega,
    show (8 * i + a) % 8 = a by omega, show (12 * j + 1 + b - 1) % 12 = b by omega]

theorem free_left {r : ℕ} (hr : r < 8 * N) : free M N m r 0 = strip r := by
  rw [free, ite_eq_left hr, ite_eq_left rfl]

theorem free_end {r : ℕ} (hr : r < 8 * N) : free M N m r (12 * m + 2) = decide (r % 8 = 4) := by
  rw [free, ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem free_right {r : ℕ} (hr : r < 8 * N) : free M N m r (12 * m + 4) = strip r := by
  rw [free, ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

theorem free_low {r c : ℕ} (hr : 8 * N ≤ r) : free M N m r c =
    decide (r = 8 * N + 1 ∧ 1 ≤ c ∧ c ≤ 12 * m ∧ ((c - 1) % 12 = 2 ∨ (c - 1) % 12 = 8)) := by
  rw [free, ite_eq_right (by omega)]

/-- The free cells of the board, region by region. -/
theorem free_cases {r c : ℕ} (h : free M N m r c = true) :
    (r < 8 * N ∧ c = 0 ∧ strip r = true) ∨
    (∃ i j a b, i < N ∧ j < m ∧ a < 8 ∧ b < 12 ∧ r = 8 * i + a ∧ c = 12 * j + 1 + b ∧
      tile (M i j) a b = true) ∨
    (r < 8 * N ∧ c = 12 * m + 2 ∧ r % 8 = 4) ∨
    (r < 8 * N ∧ c = 12 * m + 4 ∧ strip r = true) ∨
    (r = 8 * N + 1 ∧ 1 ≤ c ∧ c ≤ 12 * m ∧ ((c - 1) % 12 = 2 ∨ (c - 1) % 12 = 8)) := by
  by_cases hr : r < 8 * N
  · rw [free, ite_eq_left hr] at h
    by_cases h₀ : c = 0
    · rw [ite_eq_left h₀] at h
      exact .inl ⟨hr, h₀, h⟩
    rw [ite_eq_right h₀] at h
    by_cases h₁ : c ≤ 12 * m
    · rw [ite_eq_left h₁] at h
      exact .inr (.inl ⟨r / 8, (c - 1) / 12, r % 8, (c - 1) % 12, by omega, by omega, by omega,
        by omega, by omega, by omega, h⟩)
    rw [ite_eq_right h₁] at h
    by_cases h₂ : c = 12 * m + 2
    · rw [ite_eq_left h₂] at h
      exact .inr (.inr (.inl ⟨hr, h₂, of_decide_eq_true h⟩))
    rw [ite_eq_right h₂] at h
    by_cases h₃ : c = 12 * m + 4
    · rw [ite_eq_left h₃] at h
      exact .inr (.inr (.inr (.inl ⟨hr, h₃, h⟩)))
    rw [ite_eq_right h₃] at h
    cases h
  · rw [free_low (by omega)] at h
    exact .inr (.inr (.inr (.inr (of_decide_eq_true h))))

/-- The free cells lie on the board, on one colour of the checkerboard. -/
theorem free_bounds {r c : ℕ} (h : free M N m r c = true) :
    r < 8 * N + 2 ∧ c < 12 * m + 5 ∧ (r + c) % 2 = 0 := by
  rcases free_cases h with ⟨h₁, rfl, h₂⟩ | ⟨i, j, a, b, hi, hj, ha, hb, rfl, rfl, h₂⟩ |
    ⟨h₁, rfl, h₂⟩ | ⟨h₁, rfl, h₂⟩ | ⟨rfl, h₁, h₂, h₃⟩
  · have := of_decide_eq_true h₂
    omega
  · obtain ⟨-, -, -, h₃⟩ := tile_bounds _ a ha b (by omega) h₂
    omega
  · omega
  · have := of_decide_eq_true h₂
    omega
  · omega

end MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Internal
