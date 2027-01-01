/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Layout

/-!
# A solved board selects rows of its matrix

A solution with rectangular galaxies of the board of a matrix `M` with `2 * n` rows and `m`
columns gives a selection of rows, exactly one of the rows `2 * k` and `2 * k + 1` for each
`k < n`, such that every column has a true entry in a selected row (`exists_rows_of_feasible`).
The wire of a row carries the same value through all its tiles, the columns at the ends of the
board make the wires of the rows `2 * k` and `2 * k + 1` carry opposite values, and the line of a
column, unpaired at the top of the board and paired at its bottom, changes its state in a tile
whose entry is true and whose wire carries true.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Internal

variable {M : ℕ → ℕ → Bool} {N m : ℕ}

private theorem free_after {i j a : ℕ} (hi : i < N) (hj : j < m) (ha : a < 8) :
    free M N m (8 * i + a) (12 * j + 13) = false := by
  by_cases hj' : j + 1 < m
  · rw [show 12 * j + 13 = 12 * (j + 1) + 1 + 0 by omega, free_tile hi hj' ha (by omega)]
    exact tile_col_zero _ a ha
  · rw [free, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem free_port {i j a : ℕ} (hi : i < N) (hj : j < m) (ha : a < 8)
    (h : free M N m (8 * i + a) (12 * j + 14) = true) : a = 4 := by
  by_cases hj' : j + 1 < m
  · rw [show 12 * j + 14 = 12 * (j + 1) + 1 + 1 by omega, free_tile hi hj' ha (by omega)] at h
    exact tile_col_one _ a ha h
  · rw [show 12 * j + 14 = 12 * m + 2 by omega, free_end (by omega)] at h
    have := of_decide_eq_true h
    omega

private theorem free_below {i j b : ℕ} (hi : i < N) (hj : j < m) (hb : b < 12) :
    free M N m (8 * i + 8) (12 * j + 1 + b) = false := by
  by_cases hi' : i + 1 < N
  · rw [show 8 * i + 8 = 8 * (i + 1) + 0 by omega, free_tile hi' hj (by omega) hb]
    exact tile_row_zero _ b hb
  · rw [free_low (by omega)]
    exact decide_eq_false (by omega)

private theorem free_two {r : ℕ} (hr : r < 8 * N) (h : free M N m r 2 = true) : r % 8 = 4 := by
  by_cases hm : 0 < m
  · rw [show r = 8 * (r / 8) + r % 8 by omega, show 2 = 12 * 0 + 1 + 1 by omega,
      free_tile (by omega) hm (by omega) (by omega)] at h
    have := tile_col_one _ _ (by omega) h
    omega
  · rw [show 2 = 12 * m + 2 by omega, free_end hr] at h
    exact of_decide_eq_true h

/-- The local view of a tile in a pairing of the board. -/
private theorem tile_of_pairing {x y : ℕ → ℕ → Bool} (hp : Pairing (free M N m) x y) {i j : ℕ}
    (hi : i < N) (hj : j < m) :
    x (8 * i + 4) (12 * j + 13) = x (8 * i + 4) (12 * j + 1) ∧
      (y (8 * i) (12 * j + 3) = false → y (8 * i + 8) (12 * j + 3) = true →
        M i j = true ∧ x (8 * i + 4) (12 * j + 1) = true) := by
  have h := tile_sound (μ := M i j) (X := fun a b => x (8 * i + a) (12 * j + 1 + b))
    (Y := fun a b => y (8 * i + a) (12 * j + 1 + b)) ?cover ?row ?col (hp.apart _ _)
  · simpa using h
  · intro a ha b hb ht
    obtain ⟨h₁, h₂, -, -⟩ := tile_bounds _ a ha b (by omega) ht
    have h := hp.cover (8 * i + a) (12 * j + 1 + b) (by rw [free_tile hi hj ha hb]; exact ht)
    rwa [show 12 * j + 1 + b - 1 = 12 * j + 1 + (b - 1) by omega,
      show 8 * i + a - 1 = 8 * i + (a - 1) by omega] at h
  · intro a ha b hb hx
    obtain ⟨h₁, h₂, h₃⟩ := hp.row _ _ hx
    refine ⟨?_, ?_, fun hb' => ?_⟩
    · rcases Nat.eq_zero_or_pos b with rfl | hb₀
      · exact .inl rfl
      · right
        rwa [show 12 * j + 1 + b - 1 = 12 * j + 1 + (b - 1) by omega,
          free_tile hi hj ha (by omega)] at h₂
    · by_cases hb₁ : b = 12
      · exact .inl hb₁
      right
      by_cases hb₂ : b = 11
      · subst hb₂
        rw [show 12 * j + 1 + 11 + 1 = 12 * j + 13 by omega, free_after hi hj ha] at h₃
        cases h₃
      · rwa [show 12 * j + 1 + b + 1 = 12 * j + 1 + (b + 1) by omega,
          free_tile hi hj ha (by omega)] at h₃
    · subst hb'
      exact free_port hi hj ha (by rwa [show 12 * j + 14 = 12 * j + 1 + 12 + 1 by omega])
  · intro a ha b hb hy
    obtain ⟨h₁, h₂, h₃⟩ := hp.col _ _ hy
    refine ⟨?_, ?_, fun ha' => ?_⟩
    · rcases Nat.eq_zero_or_pos a with rfl | ha₀
      · exact .inl rfl
      · right
        rwa [show 8 * i + a - 1 = 8 * i + (a - 1) by omega, free_tile hi hj (by omega) hb] at h₂
    · by_cases ha₁ : a = 8
      · exact .inl ha₁
      right
      by_cases ha₂ : a = 7
      · subst ha₂
        rw [show 8 * i + 7 + 1 = 8 * i + 8 by omega, free_below hi hj hb] at h₃
        cases h₃
      · rwa [show 8 * i + a + 1 = 8 * i + (a + 1) by omega, free_tile hi hj (by omega) hb] at h₃
    · subst ha'
      rw [show 8 * i + 0 - 1 = 8 * (i - 1) + 7 by omega,
        free_tile (by omega) hj (by omega) hb] at h₂
      exact tile_row_seven _ b hb h₂

/-- **A solved board selects rows.** A solution with rectangular galaxies of the board of a
matrix `M` with `2 * n` rows and `m` columns gives a selection of rows, exactly one of the rows
`2 * k` and `2 * k + 1` for each `k < n`, such that every column `j < m` has a true entry of `M`
in a selected row. -/
theorem exists_rows_of_feasible {n : ℕ}
    (h : RectangularSpiralGalaxiesFeasible
      (puzzle (8 * (2 * n) + 2) (12 * m + 5) (free M (2 * n) m))) :
    ∃ t : ℕ → Bool, (∀ k < n, t (2 * k + 1) = !t (2 * k)) ∧
      ∀ j < m, ∃ i < 2 * n, M i j = true ∧ t i = true := by
  obtain ⟨x, y, hp⟩ := exists_pairing (fun r c hf => free_bounds hf) h
  have bit : ∀ b c : Bool, b = c ↔ b.toNat = c.toNat := by decide
  have hb : ∀ b : Bool, b.toNat ≤ 1 := by decide
  -- a centre pairs nothing when the cells beside it are not both free
  have nx {r c : ℕ} (h : c = 0 ∨ free M (2 * n) m r (c - 1) = false ∨
      free M (2 * n) m r (c + 1) = false) : x r c = false := by
    by_contra hx
    obtain ⟨h₁, h₂, h₃⟩ := hp.row r c (by simpa using hx)
    rcases h with h | h | h
    · omega
    · rw [h] at h₂; cases h₂
    · rw [h] at h₃; cases h₃
  have ny {r c : ℕ} (h : r = 0 ∨ free M (2 * n) m (r - 1) c = false ∨
      free M (2 * n) m (r + 1) c = false) : y r c = false := by
    by_contra hy
    obtain ⟨h₁, h₂, h₃⟩ := hp.col r c (by simpa using hy)
    rcases h with h | h | h
    · omega
    · rw [h] at h₂; cases h₂
    · rw [h] at h₃; cases h₃
  refine ⟨fun i => x (8 * i + 4) 1, fun k hk => ?_, fun j hj => ?_⟩
  · -- the column of free cells on the left joins the wires of the rows `2 * k` and `2 * k + 1`
    have cell (e : ℕ) (he : e = 4 ∨ e = 6 ∨ e = 8 ∨ e = 10 ∨ e = 12) :=
      hp.cover (16 * k + e) 0 (by
        rw [free_left (by omega), strip]
        exact decide_eq_true (by omega))
    have c₄ := cell 4 (by omega)
    have c₆ := cell 6 (by omega)
    have c₈ := cell 8 (by omega)
    have c₁₀ := cell 10 (by omega)
    have c₁₂ := cell 12 (by omega)
    have z (r : ℕ) : x r 0 = false := nx (.inl rfl)
    have w (e : ℕ) (he : e = 6 ∨ e = 8 ∨ e = 10) : x (16 * k + e) 1 = false :=
      nx (.inr (.inr (by
        by_contra hf
        have := free_two (M := M) (m := m) (N := 2 * n) (r := 16 * k + e) (by omega)
          (by simpa using hf)
        omega)))
    have u₃ : y (16 * k + 4 - 1) 0 = false := ny (.inr (.inl (by
      rw [free_left (by omega), strip]
      exact decide_eq_false (by omega))))
    have u₁₃ : y (16 * k + 12 + 1) 0 = false := ny (.inr (.inr (by
      rw [free_left (by omega), strip]
      exact decide_eq_false (by omega))))
    simp only [Nat.zero_sub, Nat.zero_add, z, Bool.toNat_false, Nat.zero_add] at c₄ c₆ c₈ c₁₀ c₁₂
    rw [u₃, Bool.toNat_false] at c₄
    rw [u₁₃, Bool.toNat_false] at c₁₂
    rw [w 6 (by omega)] at c₆
    rw [w 8 (by omega)] at c₈
    rw [w 10 (by omega)] at c₁₀
    rw [show 16 * k + 6 - 1 = 16 * k + 4 + 1 by omega] at c₆
    rw [show 16 * k + 8 - 1 = 16 * k + 6 + 1 by omega] at c₈
    rw [show 16 * k + 10 - 1 = 16 * k + 8 + 1 by omega] at c₁₀
    rw [show 16 * k + 12 - 1 = 16 * k + 10 + 1 by omega] at c₁₂
    change x (8 * (2 * k + 1) + 4) 1 = !x (8 * (2 * k) + 4) 1
    rw [show 8 * (2 * k + 1) + 4 = 16 * k + 12 by omega, show 8 * (2 * k) + 4 = 16 * k + 4 by omega]
    simp only [Bool.toNat_false, Nat.zero_add, Nat.add_zero] at c₄ c₆ c₈ c₁₀ c₁₂
    have := hb (y (16 * k + 4 + 1) 0)
    have := hb (y (16 * k + 6 + 1) 0)
    have := hb (y (16 * k + 8 + 1) 0)
    have := hb (y (16 * k + 10 + 1) 0)
    cases h₁ : x (16 * k + 4) 1 <;> cases h₂ : x (16 * k + 12) 1 <;>
      simp only [h₁, h₂, Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_eq_false] at c₄ c₁₂ ⊢ <;> omega
  · -- the line of the column changes its state in some tile
    have top : y (8 * 0) (12 * j + 3) = false := ny (.inl rfl)
    have bottom : y (8 * (2 * n)) (12 * j + 3) = true := by
      have h := hp.cover (8 * (2 * n) + 1) (12 * j + 3) (by
        rw [free_low (by omega)]
        exact decide_eq_true (by omega))
      have h₁ : x (8 * (2 * n) + 1) (12 * j + 3 - 1) = false := nx (.inr (.inl (by
        rw [free_low (by omega)]
        exact decide_eq_false (by omega))))
      have h₂ : x (8 * (2 * n) + 1) (12 * j + 3 + 1) = false := nx (.inr (.inr (by
        rw [free_low (by omega)]
        exact decide_eq_false (by omega))))
      have h₃ : y (8 * (2 * n) + 1 + 1) (12 * j + 3) = false := ny (.inr (.inr (by
        rw [free_low (by omega)]
        exact decide_eq_false (by omega))))
      rw [h₁, h₂, h₃, show 8 * (2 * n) + 1 - 1 = 8 * (2 * n) by omega] at h
      simp only [Bool.toNat_false, Nat.zero_add, Nat.add_zero, Bool.toNat_eq_one] at h
      exact h
    -- the first tile below which the line is paired
    have hex : ∃ i, y (8 * i) (12 * j + 3) = true := ⟨_, bottom⟩
    classical
    let i₀ := Nat.find hex
    have hi₀ : y (8 * i₀) (12 * j + 3) = true := Nat.find_spec hex
    have hle : i₀ ≤ 2 * n := Nat.find_min' hex bottom
    have hpos : 0 < i₀ := by
      by_contra h₀
      rw [show i₀ = 0 by omega, top] at hi₀
      cases hi₀
    have hprev : y (8 * (i₀ - 1)) (12 * j + 3) = false := by
      simpa using Nat.find_min hex (show i₀ - 1 < i₀ by omega)
    obtain ⟨h₁, h₂⟩ := (tile_of_pairing hp (i := i₀ - 1) (by omega) hj).2 hprev
      (by rwa [show 8 * (i₀ - 1) + 8 = 8 * i₀ by omega])
    refine ⟨i₀ - 1, by omega, h₁, ?_⟩
    -- the wire carries the same value through the tiles of its row
    have const : ∀ l < m, x (8 * (i₀ - 1) + 4) (12 * l + 1) = x (8 * (i₀ - 1) + 4) 1 := by
      intro l hl
      induction l with
      | zero => rfl
      | succ l ih =>
        rw [show 12 * (l + 1) + 1 = 12 * l + 13 by omega,
          (tile_of_pairing hp (i := i₀ - 1) (by omega) (by omega)).1, ih (by omega)]
    change x (8 * (i₀ - 1) + 4) 1 = true
    rw [← const j hj]
    exact h₂

end MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Internal
