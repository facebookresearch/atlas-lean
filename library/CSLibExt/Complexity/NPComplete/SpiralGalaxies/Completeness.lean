/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SpiralGalaxies.Layout

/-!
# A selection of rows solves the puzzle of a matrix

If a selection of the rows of a matrix `M`, with exactly one of the rows `2 * k` and `2 * k + 1` for
each `k < n`, meets every column in a true entry, then the puzzle `puzzle M (2 * n) m` has a
solution (`feasible_of_rows`).

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies.MatrixPuzzle

/-- The owner of the free cell `(a, b)` of tile `(i, j)` on the wire of a row or in the middle of
the tile, when `t` selects rows and `s j` is a selected row for the column `j`. -/
private def inner (t : ℕ → Bool) (s : ℕ → ℕ) (i j : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 1, 4 => if s j = i then (16 * i + 3, 28 * j + 6) else (16 * i + 3, 28 * j + 11)
  | 1, 6 => if s j = i then (16 * i + 3, 28 * j + 16) else (16 * i + 3, 28 * j + 11)
  | 2, 4 => if t i then (16 * i + 5, 28 * j + 7) else (16 * i + 3, 28 * j + 11)
  | 0, 6 => if t i then (16 * i + 1, 28 * j + 15) else (16 * i + 3, 28 * j + 11)
  | 2, 0 => if t i then (16 * i + 5, 28 * j - 1) else (16 * i + 5, 28 * j + 3)
  | 2, 2 => if t i then (16 * i + 5, 28 * j + 7) else (16 * i + 5, 28 * j + 3)
  | 0, 8 => if t i then (16 * i + 1, 28 * j + 15) else (16 * i + 1, 28 * j + 19)
  | 0, 10 => if t i then (16 * i + 3, 28 * j + 21) else (16 * i + 1, 28 * j + 19)
  | 2, 10 => if t i then (16 * i + 3, 28 * j + 21) else (16 * i + 5, 28 * j + 23)
  | 2, 12 => if t i then (16 * i + 5, 28 * j + 27) else (16 * i + 5, 28 * j + 23)
  | _, _ => (0, 0)

/-- The owner of the free cell in row `r` of the left line (`b = 1`) or of the right line (`b = 9`)
of the column `j` of tiles. -/
private def line (s : ℕ → ℕ) (r j b : ℕ) : ℕ × ℕ :=
  if r = 8 * s j + 1 then (2 * r + 1, if b = 1 then 28 * j + 6 else 28 * j + 16)
  else if (r < 8 * s j + 1 ∧ r % 4 = 1) ∨ (8 * s j + 1 < r ∧ r % 4 = 3) then
    (2 * r + 3, 28 * j + 2 * b + 1)
  else (2 * r - 1, 28 * j + 2 * b + 1)

/-- The owner of the free cell in row `r` of the first or of the last column, both of which join
the wires of the rows `2 * (r / 16)` and `2 * (r / 16) + 1`. -/
private def strip (t : ℕ → Bool) (r c : ℕ) : ℕ × ℕ :=
  if (r % 16 = 2 ∧ t (2 * (r / 16)) = false) ∨ (r % 16 = 10 ∧ t (2 * (r / 16)) = true) then
    (2 * r + 1, if c = 0 then 3 else 2 * c - 1)
  else if (r % 4 = 2 ∧ r % 16 ≠ 10 ∧ t (2 * (r / 16)) = true) ∨
      (r % 4 = 0 ∧ t (2 * (r / 16)) = false) then (2 * r + 3, 2 * c + 1)
  else (2 * r - 1, 2 * c + 1)

/-- The owner map of the solution of the puzzle of `M` when `t` selects rows and `s j` is a
selected row with a true entry in the column `j`. -/
private def own (M : ℕ → ℕ → Bool) (N m : ℕ) (t : ℕ → Bool) (s : ℕ → ℕ) (r c : ℕ) : ℕ × ℕ :=
  if Free N m r c then
    if c = 0 ∨ c = 14 * m + 2 then strip t r c
    else if c % 14 = 1 ∨ c % 14 = 9 then line s r (c / 14) (c % 14)
    else inner t s (r / 8) (c / 14) (r % 8) (c % 14)
  else (2 * r + 1, if Dom M N m r c then 2 * c + 2 else
    if 1 ≤ c ∧ Dom M N m r (c - 1) then 2 * c else 2 * c + 1)

section

variable {M : ℕ → ℕ → Bool} {N m : ℕ} {t : ℕ → Bool} {s : ℕ → ℕ}

private theorem core_own {r c : ℕ} (h : ¬ Free N m r c) :
    Core M N m r c (own M N m t s r c).1 (own M N m t s r c).2 := by
  unfold own
  rw [ite_eq_right h]
  refine ⟨h, rfl, ?_⟩
  dsimp only
  split_ifs with h₁ h₂
  · exact .inl ⟨rfl, h₁⟩
  · exact .inr (.inl ⟨rfl, h₂⟩)
  · exact .inr (.inr ⟨rfl, h₁, h₂⟩)

private theorem own_of_core {r c a b : ℕ} (h : Core M N m r c a b) : own M N m t s r c = (a, b) :=
  Prod.ext ((core_own h.1).unique h).1 ((core_own h.1).unique h).2

private theorem own_inner {i j a b : ℕ} (ha : a < 8) (hb : b < 14)
    (hF : Free N m (8 * i + a) (14 * j + b)) (hb₁ : b ≠ 1) (hb₉ : b ≠ 9) (h₀ : 14 * j + b ≠ 0)
    (h₁ : 14 * j + b ≠ 14 * m + 2) :
    own M N m t s (8 * i + a) (14 * j + b) = inner t s i j a b := by
  unfold own
  rw [ite_eq_left hF, ite_eq_right (by omega), ite_eq_right (by omega),
    show (8 * i + a) / 8 = i by omega, show (14 * j + b) / 14 = j by omega,
    show (8 * i + a) % 8 = a by omega, show (14 * j + b) % 14 = b by omega]

private theorem own_line {r j b : ℕ} (hr : r % 2 = 1) (hb : b = 1 ∨ b = 9) (hj : j < m) :
    own M N m t s r (14 * j + b) = line s r j b := by
  have hF : Free N m r (14 * j + b) := .inr ⟨hr, by omega, by omega⟩
  unfold own
  rw [ite_eq_left hF, ite_eq_right (by omega), ite_eq_left (by omega),
    show (14 * j + b) / 14 = j by omega, show (14 * j + b) % 14 = b by omega]

private theorem own_strip {r c : ℕ} (hr : r < 8 * N) (hr' : r % 2 = 0) (hr₂ : 2 ≤ r % 16)
    (hr₁₀ : r % 16 ≤ 10) (hc : c = 0 ∨ c = 14 * m + 2) :
    own M N m t s r c = strip t r c := by
  have hF : Free N m r c := by
    refine .inl ⟨hr, ?_⟩
    by_cases h : r % 8 = 2
    · exact .inr (.inl ⟨h, by omega⟩)
    · exact .inr (.inr (.inr ⟨hc, by omega⟩))
  unfold own
  rw [ite_eq_left hF, ite_eq_left hc]

/-- A free cell whose owner is opposite to a free cell with the same owner, and beside a cell of
its owner or beside a free cell with that property. -/
private def Good (M : ℕ → ℕ → Bool) (N m : ℕ) (o : ℕ → ℕ → ℕ × ℕ) (r c : ℕ) : Prop :=
  ∃ a b r' c' u v, o r c = (a, b) ∧ r' < 8 * N + 2 ∧ c' < 14 * m + 3 ∧ r' + r + 1 = a ∧
    c' + c + 1 = b ∧ o r' c' = (a, b) ∧ u < 8 * N + 2 ∧ v < 14 * m + 3 ∧ Core M N m u v a b ∧
    (Beside r c u v ∨ (r % 8 ≠ 1 ∧ (c % 14 = 4 ∨ c % 14 = 6) ∧ ∃ x y, x < 8 * N + 2 ∧
      y < 14 * m + 3 ∧ x % 8 = 1 ∧ Free N m x y ∧ Beside r c x y ∧ o x y = (a, b)))

/-- An owner map that is good on free cells solves the puzzle. -/
private theorem feasible_of_good
    (h : ∀ r c, r < 8 * N + 2 → c < 14 * m + 3 → Free N m r c → Good M N m (own M N m t s) r c) :
    SpiralGalaxiesFeasible (puzzle M N m) := by
  refine feasible_of_owner (by omega) (by omega) (own M N m t s)
    (fun r c => if Free N m r c then if r % 8 = 1 ∨ ¬ (c % 14 = 4 ∨ c % 14 = 6) then 2 else 3
      else if 1 ≤ c ∧ Dom M N m r (c - 1) then 1 else 0)
    (fun r c hr hc => ?_) (fun a b r c ha hb hm hr hc ht => own_of_core (core_of_touches hm ht))
    (fun r c hr hc => ?_) (fun r c hr hc => ?_)
  · by_cases hF : Free N m r c
    · obtain ⟨a, b, r', c', u, v, ho, -, -, -, -, -, hu, hv, hcore, -⟩ := h r c hr hc hF
      rw [ho]
      obtain ⟨hm, ht⟩ := hcore.mark
      unfold Touches at ht
      exact ⟨by dsimp only; omega, by dsimp only; omega, hm⟩
    · obtain ⟨hm, ht⟩ := (core_own (M := M) (t := t) (s := s) hF).mark
      unfold Touches at ht
      exact ⟨by omega, by omega, hm⟩
  · by_cases hF : Free N m r c
    · obtain ⟨a, b, r', c', u, v, ho, hr', hc', h₁, h₂, ho', -⟩ := h r c hr hc hF
      rw [ho]
      exact ⟨r', c', hr', hc', h₁, h₂, ho'⟩
    · have hcore := core_own (M := M) (t := t) (s := s) hF
      obtain ⟨-, h₁, h₂⟩ := id hcore
      obtain ⟨c', hc', h₂⟩ : ∃ c' < 14 * m + 3, c' + c + 1 = (own M N m t s r c).2 := by
        rcases h₂ with ⟨h₂, hd⟩ | ⟨h₂, hc₁, hd⟩ | ⟨h₂, -⟩
        · exact ⟨c + 1, hd.lt.2, by omega⟩
        · exact ⟨c - 1, by omega, by omega⟩
        · exact ⟨c, hc, by omega⟩
      exact ⟨r, c', hr, hc', by omega, h₂, own_of_core (hcore.mirror (by omega) h₂)⟩
  · by_cases hF : Free N m r c
    · obtain ⟨a, b, r', c', u, v, ho, -, -, -, -, -, hu, hv, hcore, hbe | ⟨hr₁, hc₁, x, y, hx, hy,
        hx₁, hxy, hbe, ho'⟩⟩ := h r c hr hc hF
      · refine .inr ⟨u, v, hu, hv, hbe, (own_of_core hcore).trans ho.symm, ?_⟩
        rw [ite_eq_right hcore.1, ite_eq_left hF]
        split_ifs <;> omega
      · refine .inr ⟨x, y, hx, hy, hbe, ho'.trans ho.symm, ?_⟩
        rw [ite_eq_left hxy, ite_eq_left (.inl hx₁), ite_eq_left hF, ite_eq_right (by omega)]
        omega
    · have hcore := core_own (M := M) (t := t) (s := s) hF
      obtain ⟨-, h₁, ⟨h₂, -⟩ | ⟨h₂, hc₁, hd⟩ | ⟨h₂, -⟩⟩ := id hcore
      · exact .inl (by omega)
      · refine .inr ⟨r, c - 1, hr, by omega, by unfold Beside; omega,
          own_of_core (hcore.mirror (by omega) (by omega)), ?_⟩
        have hd' : ¬ (1 ≤ c - 1 ∧ Dom M N m r (c - 1 - 1)) := fun h => by
          obtain ⟨h₀, -, -, -, h₃, -⟩ := h
          obtain ⟨-, -, -, h₄, -⟩ := hd
          omega
        rw [ite_eq_right hd.not_free, ite_eq_right hd', ite_eq_right hF, ite_eq_left ⟨hc₁, hd⟩]
        omega
      · exact .inl (by omega)

private theorem core_single {u v a b : ℕ} (hF : ¬ Free N m u v)
    (hd : u % 8 ≠ 1 ∨ (v % 14 ≠ 2 ∧ v % 14 ≠ 3 ∧ v % 14 ≠ 7 ∧ v % 14 ≠ 8) ∨ 14 * m < v)
    (ha : a = 2 * u + 1) (hb : b = 2 * v + 1) : Core M N m u v a b := by
  refine ⟨hF, ha, .inr (.inr ⟨hb, fun h => ?_, fun h => ?_⟩)⟩
  · obtain ⟨-, h₁, h₂, h₃, -⟩ := h; omega
  · obtain ⟨h₀, -, h₁, h₂, h₃, -⟩ := h; omega

/-- The list of the free cells of a puzzle. -/
private theorem free_cases {r c : ℕ} (hr : r < 8 * N + 2) (hc : c < 14 * m + 3)
    (hF : Free N m r c) :
    (∃ i j, i < N ∧ j < m ∧
      ((r = 8 * i + 1 ∧ c = 14 * j + 4) ∨ (r = 8 * i + 1 ∧ c = 14 * j + 6) ∨
        (r = 8 * i + 2 ∧ c = 14 * j + 4) ∨ (r = 8 * i ∧ c = 14 * j + 6) ∨
        (r = 8 * i + 2 ∧ c = 14 * j + 14) ∨ (r = 8 * i + 2 ∧ c = 14 * j + 2) ∨
        (r = 8 * i ∧ c = 14 * j + 8) ∨ (r = 8 * i ∧ c = 14 * j + 10) ∨
        (r = 8 * i + 2 ∧ c = 14 * j + 10) ∨ (r = 8 * i + 2 ∧ c = 14 * j + 12))) ∨
    (∃ k j b, k ≤ 4 * N ∧ j < m ∧ (b = 1 ∨ b = 9) ∧ r = 2 * k + 1 ∧ c = 14 * j + b) ∨
    (∃ k e, 16 * k + e < 8 * N ∧ (e = 2 ∨ e = 4 ∨ e = 6 ∨ e = 8 ∨ e = 10) ∧ r = 16 * k + e ∧
      (c = 0 ∨ c = 14 * m + 2)) := by
  rcases hF with ⟨h₀, ⟨h₁, h₂ | h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂ | h₂ | h₂⟩ | ⟨h₁, h₂⟩⟩ | ⟨h₁, h₂, h₃⟩
  · exact .inl ⟨r / 8, c / 14, by omega, by omega, .inl (by omega)⟩
  · exact .inl ⟨r / 8, c / 14, by omega, by omega, .inr (.inl (by omega))⟩
  · by_cases hc₀ : c = 0 ∨ c = 14 * m + 2
    · exact .inr (.inr ⟨r / 16, r % 16, by omega, by omega, by omega, hc₀⟩)
    rcases h₂ with h₂ | h₂ | h₂ | h₂ | h₂
    · refine .inl ⟨r / 8, c / 14 - 1, by omega, by omega, ?_⟩
      exact .inr (.inr (.inr (.inr (.inl (by omega)))))
    · refine .inl ⟨r / 8, c / 14, by omega, by omega, ?_⟩
      exact .inr (.inr (.inr (.inr (.inr (.inl (by omega))))))
    · exact .inl ⟨r / 8, c / 14, by omega, by omega, .inr (.inr (.inl (by omega)))⟩
    · refine .inl ⟨r / 8, c / 14, by omega, by omega, ?_⟩
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))
    · refine .inl ⟨r / 8, c / 14, by omega, by omega, ?_⟩
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by omega)))))))))
  · exact .inl ⟨r / 8, c / 14, by omega, by omega, .inr (.inr (.inr (.inl (by omega))))⟩
  · refine .inl ⟨r / 8, c / 14, by omega, by omega, ?_⟩
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))
  · refine .inl ⟨r / 8, c / 14, by omega, by omega, ?_⟩
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))
  · exact .inr (.inr ⟨r / 16, r % 16, by omega, by omega, by omega, h₁⟩)
  · exact .inr (.inl ⟨r / 2, c / 14, c % 14, by omega, by omega, h₂, by omega, by omega⟩)

section owners

variable {i j : ℕ} (hi : i < N)
include hi

private theorem own_rung_left : own M N m t s (8 * i + 1) (14 * j + 4) =
    if s j = i then (16 * i + 3, 28 * j + 6) else (16 * i + 3, 28 * j + 11) :=
  own_inner (a := 1) (b := 4) (by omega) (by omega)
    (.inl ⟨by omega, .inl ⟨by omega, by omega⟩⟩) (by omega) (by omega) (by omega) (by omega)

private theorem own_rung_right : own M N m t s (8 * i + 1) (14 * j + 6) =
    if s j = i then (16 * i + 3, 28 * j + 16) else (16 * i + 3, 28 * j + 11) :=
  own_inner (a := 1) (b := 6) (by omega) (by omega)
    (.inl ⟨by omega, .inl ⟨by omega, by omega⟩⟩) (by omega) (by omega) (by omega) (by omega)

private theorem own_wire_left : own M N m t s (8 * i + 2) (14 * j + 4) =
    if t i then (16 * i + 5, 28 * j + 7) else (16 * i + 3, 28 * j + 11) :=
  own_inner (a := 2) (b := 4) (by omega) (by omega)
    (.inl ⟨by omega, .inr (.inl ⟨by omega, by omega⟩)⟩) (by omega) (by omega) (by omega) (by omega)

private theorem own_wire_right : own M N m t s (8 * i) (14 * j + 6) =
    if t i then (16 * i + 1, 28 * j + 15) else (16 * i + 3, 28 * j + 11) :=
  own_inner (a := 0) (b := 6) (by omega) (by omega)
    (.inl ⟨by omega, .inr (.inr (.inl ⟨by omega, by omega⟩))⟩) (by omega) (by omega) (by omega)
    (by omega)

private theorem own_wire_two (hj : j < m) (ht : t i = true) :
    own M N m t s (8 * i + 2) (14 * j + 2) = (16 * i + 5, 28 * j + 7) :=
  (own_inner (a := 2) (b := 2) (by omega) (by omega)
    (.inl ⟨by omega, .inr (.inl ⟨by omega, by omega⟩)⟩) (by omega) (by omega) (by omega)
    (by omega)).trans (ite_eq_left ht)

private theorem own_wire_eight : own M N m t s (8 * i) (14 * j + 8) =
    if t i then (16 * i + 1, 28 * j + 15) else (16 * i + 1, 28 * j + 19) :=
  own_inner (a := 0) (b := 8) (by omega) (by omega)
    (.inl ⟨by omega, .inr (.inr (.inl ⟨by omega, by omega⟩))⟩) (by omega) (by omega) (by omega)
    (by omega)

private theorem own_wire_ten : own M N m t s (8 * i) (14 * j + 10) =
    if t i then (16 * i + 3, 28 * j + 21) else (16 * i + 1, 28 * j + 19) :=
  own_inner (a := 0) (b := 10) (by omega) (by omega)
    (.inl ⟨by omega, .inr (.inr (.inl ⟨by omega, by omega⟩))⟩) (by omega) (by omega) (by omega)
    (by omega)

private theorem own_wire_ten' : own M N m t s (8 * i + 2) (14 * j + 10) =
    if t i then (16 * i + 3, 28 * j + 21) else (16 * i + 5, 28 * j + 23) :=
  own_inner (a := 2) (b := 10) (by omega) (by omega)
    (.inl ⟨by omega, .inr (.inl ⟨by omega, by omega⟩)⟩) (by omega) (by omega) (by omega) (by omega)

private theorem own_wire_twelve : own M N m t s (8 * i + 2) (14 * j + 12) =
    if t i then (16 * i + 5, 28 * j + 27) else (16 * i + 5, 28 * j + 23) :=
  own_inner (a := 2) (b := 12) (by omega) (by omega)
    (.inl ⟨by omega, .inr (.inl ⟨by omega, by omega⟩)⟩) (by omega) (by omega) (by omega) (by omega)

private theorem own_wire_next (ht : t i = true) :
    own M N m t s (8 * i + 2) (14 * j + 14) = (16 * i + 5, 28 * j + 27) :=
  (own_inner (i := i) (j := j + 1) (a := 2) (b := 0) (by omega) (by omega)
    (.inl ⟨by omega, .inr (.inl ⟨by omega, by omega⟩)⟩) (by omega) (by omega) (by omega)
    (by omega)).trans (ite_eq_left ht)

end owners

/-- The two free cells around a boundary of a tile when their row is not selected. -/
private theorem own_wire_boundary {i j : ℕ} {n : ℕ} (hN : N = 2 * n)
    (ht : ∀ k < n, t (2 * k + 1) = !t (2 * k)) (hi : i < N) (hj : j ≤ m) (hti : t i = false) :
    own M N m t s (8 * i + 2) (14 * j) = (16 * i + 5, 28 * j + 3) ∧
      own M N m t s (8 * i + 2) (14 * j + 2) = (16 * i + 5, 28 * j + 3) := by
  have hstrip (c : ℕ) (hc : c = 0 ∨ c = 14 * m + 2) :
      own M N m t s (8 * i + 2) c = (16 * i + 5, if c = 0 then 3 else 2 * c - 1) := by
    rw [own_strip (by omega) (by omega) (by omega) (by omega) hc]
    unfold strip
    rw [ite_eq_left]
    · exact Prod.ext (by dsimp only; omega) rfl
    · obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
      · exact .inl ⟨by omega, by rwa [show (8 * (2 * k) + 2) / 16 = k by omega]⟩
      · refine .inr ⟨by omega, ?_⟩
        rw [show (8 * (2 * k + 1) + 2) / 16 = k by omega]
        simpa [hti] using ht k (by omega)
  constructor
  · rcases j with _ | j
    · rw [Nat.mul_zero, hstrip 0 (.inl rfl)]; rfl
    · exact (own_inner (i := i) (j := j + 1) (a := 2) (b := 0) (by omega) (by omega)
        (.inl ⟨by omega, .inr (.inl ⟨by omega, by omega⟩)⟩) (by omega) (by omega) (by omega)
        (by omega)).trans (ite_eq_right (by simp [hti]))
  · rcases hj.lt_or_eq with hj | rfl
    · exact (own_inner (a := 2) (b := 2) (by omega) (by omega)
        (.inl ⟨by omega, .inr (.inl ⟨by omega, by omega⟩)⟩) (by omega) (by omega) (by omega)
        (by omega)).trans (ite_eq_right (by simp [hti]))
    · rw [hstrip _ (.inr rfl), ite_eq_right (by omega)]
      exact Prod.ext rfl (by dsimp only; omega)

/-- The two free cells around a link of the first or of the last column. -/
private theorem own_strip_link {k e c : ℕ} (hk : 16 * k + e + 2 < 8 * N)
    (he : e = 2 ∨ e = 4 ∨ e = 6 ∨ e = 8)
    (hT : t (2 * k) = decide (e % 4 = 2)) (hc : c = 0 ∨ c = 14 * m + 2) :
    own M N m t s (16 * k + e) c = (32 * k + 2 * e + 3, 2 * c + 1) ∧
      own M N m t s (16 * k + e + 2) c = (32 * k + 2 * e + 3, 2 * c + 1) := by
  constructor <;> rw [own_strip (by omega) (by omega) (by omega) (by omega) hc] <;> unfold strip
  · rw [show (16 * k + e) / 16 = k by omega, hT]
    rcases he with rfl | rfl | rfl | rfl
    · rw [ite_eq_right (by simp), ite_eq_left (.inl ⟨by omega, by omega, by decide⟩)]
      exact Prod.ext (by dsimp only; omega) rfl
    · rw [ite_eq_right (by omega), ite_eq_left (.inr ⟨by omega, by decide⟩)]
      exact Prod.ext (by dsimp only; omega) rfl
    · rw [ite_eq_right (by omega), ite_eq_left (.inl ⟨by omega, by omega, by decide⟩)]
      exact Prod.ext (by dsimp only; omega) rfl
    · rw [ite_eq_right (by omega), ite_eq_left (.inr ⟨by omega, by decide⟩)]
      exact Prod.ext (by dsimp only; omega) rfl
  · rw [show (16 * k + e + 2) / 16 = k by omega, hT]
    rcases he with rfl | rfl | rfl | rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by simp; omega)]
      exact Prod.ext (by dsimp only; omega) rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by simp; omega)]
      exact Prod.ext (by dsimp only; omega) rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by simp; omega)]
      exact Prod.ext (by dsimp only; omega) rfl
    · rw [ite_eq_right (by simp; omega), ite_eq_right (by omega)]
      exact Prod.ext (by dsimp only; omega) rfl

/-- The two free cells around a link of a line. -/
private theorem own_line_link {k j b : ℕ} (hj : j < m) (hb : b = 1 ∨ b = 9)
    (hk : (k < 4 * s j ∧ k % 2 = 0) ∨ (4 * s j < k ∧ k % 2 = 1)) :
    own M N m t s (2 * k + 1) (14 * j + b) = (4 * k + 5, 28 * j + 2 * b + 1) ∧
      own M N m t s (2 * k + 3) (14 * j + b) = (4 * k + 5, 28 * j + 2 * b + 1) := by
  constructor <;> rw [own_line (by omega) hb hj] <;> unfold line
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact Prod.ext (by dsimp only; omega) rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact Prod.ext (by dsimp only; omega) rfl

/-- The free cells of the two lines at the rung of their column. -/
private theorem own_line_rung {j b : ℕ} (hj : j < m) (hb : b = 1 ∨ b = 9) :
    own M N m t s (8 * s j + 1) (14 * j + b) =
      (16 * s j + 3, if b = 1 then 28 * j + 6 else 28 * j + 16) := by
  rw [own_line (by omega) hb hj]
  unfold line
  rw [ite_eq_left rfl]
  exact Prod.ext (by dsimp only; omega) rfl

/-- Two opposite free cells beside a cell with its own centre are good if it owns them. -/
private theorem good_link {o : ℕ → ℕ → ℕ × ℕ} {r c r' c' u v a b : ℕ} (hr : r < 8 * N + 2)
    (hc : c < 14 * m + 3) (hr' : r' < 8 * N + 2) (hc' : c' < 14 * m + 3) (h : o r c = (a, b))
    (h' : o r' c' = (a, b)) (ha : a = 2 * u + 1) (hb : b = 2 * v + 1) (hF : ¬ Free N m u v)
    (hd : u % 8 ≠ 1 ∨ (v % 14 ≠ 2 ∧ v % 14 ≠ 3 ∧ v % 14 ≠ 7 ∧ v % 14 ≠ 8) ∨ 14 * m < v)
    (hcc : (r' = u ∧ r = u ∧ c + 1 = v ∧ v + 1 = c') ∨ (c' = v ∧ c = v ∧ r + 1 = u ∧ u + 1 = r')) :
    Good M N m o r c ∧ Good M N m o r' c' := by
  have hcore : Core M N m u v a b := core_single hF hd ha hb
  exact ⟨⟨a, b, r', c', u, v, h, hr', hc', by omega, by omega, h', by omega, by omega, hcore,
      .inl (by unfold Beside; omega)⟩,
    ⟨a, b, r, c, u, v, h', hr, hc, by omega, by omega, h, by omega, by omega, hcore,
      .inl (by unfold Beside; omega)⟩⟩

/-- **The owner map is good on free cells.** -/
private theorem good_own {n : ℕ} (hN : N = 2 * n) (ht : ∀ k < n, t (2 * k + 1) = !t (2 * k))
    (hs : ∀ j < m, s j < N ∧ M (s j) j = true ∧ t (s j) = true) {r c : ℕ} (hr : r < 8 * N + 2)
    (hc : c < 14 * m + 3) (hF : Free N m r c) : Good M N m (own M N m t s) r c := by
  -- the links on the wire of a row
  have hbd (i j : ℕ) (hi : i < N) (hj : j ≤ m) (h : t i = false) :
      Good M N m (own M N m t s) (8 * i + 2) (14 * j) ∧
        Good M N m (own M N m t s) (8 * i + 2) (14 * j + 2) := by
    obtain ⟨h₁, h₂⟩ := own_wire_boundary (M := M) (s := s) hN ht hi hj h
    exact good_link (u := 8 * i + 2) (v := 14 * j + 1) (by omega) (by omega) (by omega) (by omega)
      h₁ h₂ (by omega) (by omega) (by unfold Free; omega) (by omega) (by omega)
  have h₃ (i j : ℕ) (hi : i < N) (hj : j < m) (h : t i = true) :
      Good M N m (own M N m t s) (8 * i + 2) (14 * j + 2) ∧
        Good M N m (own M N m t s) (8 * i + 2) (14 * j + 4) :=
    good_link (u := 8 * i + 2) (v := 14 * j + 3) (by omega) (by omega) (by omega) (by omega)
      (own_wire_two hi hj h) ((own_wire_left hi).trans (ite_eq_left h)) (by omega) (by omega)
      (by unfold Free; omega) (by omega) (by omega)
  have h₇ (i j : ℕ) (hi : i < N) (hj : j < m) (h : t i = true) :
      Good M N m (own M N m t s) (8 * i) (14 * j + 6) ∧
        Good M N m (own M N m t s) (8 * i) (14 * j + 8) :=
    good_link (u := 8 * i) (v := 14 * j + 7) (by omega) (by omega) (by omega) (by omega)
      ((own_wire_right hi).trans (ite_eq_left h)) ((own_wire_eight hi).trans (ite_eq_left h))
      (by omega) (by omega) (by unfold Free; omega) (by omega) (by omega)
  have h₉ (i j : ℕ) (hi : i < N) (hj : j < m) (h : ¬ t i = true) :
      Good M N m (own M N m t s) (8 * i) (14 * j + 8) ∧
        Good M N m (own M N m t s) (8 * i) (14 * j + 10) :=
    good_link (u := 8 * i) (v := 14 * j + 9) (by omega) (by omega) (by omega) (by omega)
      ((own_wire_eight hi).trans (ite_eq_right h)) ((own_wire_ten hi).trans (ite_eq_right h))
      (by omega) (by omega) (by unfold Free; omega) (by omega) (by omega)
  have h₁₀ (i j : ℕ) (hi : i < N) (hj : j < m) (h : t i = true) :
      Good M N m (own M N m t s) (8 * i) (14 * j + 10) ∧
        Good M N m (own M N m t s) (8 * i + 2) (14 * j + 10) :=
    good_link (u := 8 * i + 1) (v := 14 * j + 10) (by omega) (by omega) (by omega) (by omega)
      ((own_wire_ten hi).trans (ite_eq_left h)) ((own_wire_ten' hi).trans (ite_eq_left h))
      (by omega) (by omega) (by unfold Free; omega) (by omega) (by omega)
  have h₁₁ (i j : ℕ) (hi : i < N) (hj : j < m) (h : ¬ t i = true) :
      Good M N m (own M N m t s) (8 * i + 2) (14 * j + 10) ∧
        Good M N m (own M N m t s) (8 * i + 2) (14 * j + 12) :=
    good_link (u := 8 * i + 2) (v := 14 * j + 11) (by omega) (by omega) (by omega) (by omega)
      ((own_wire_ten' hi).trans (ite_eq_right h)) ((own_wire_twelve hi).trans (ite_eq_right h))
      (by omega) (by omega) (by unfold Free; omega) (by omega) (by omega)
  have h₁₃ (i j : ℕ) (hi : i < N) (hj : j < m) (h : t i = true) :
      Good M N m (own M N m t s) (8 * i + 2) (14 * j + 12) ∧
        Good M N m (own M N m t s) (8 * i + 2) (14 * j + 14) :=
    good_link (u := 8 * i + 2) (v := 14 * j + 13) (by omega) (by omega) (by omega) (by omega)
      ((own_wire_twelve hi).trans (ite_eq_left h)) (own_wire_next hi h)
      (by omega) (by omega) (by unfold Free; omega) (by omega) (by omega)
  -- the links of the lines and of the first and last columns
  have hline (k j b : ℕ) (hk : k < 4 * N) (hj : j < m) (hb : b = 1 ∨ b = 9)
      (h : (k < 4 * s j ∧ k % 2 = 0) ∨ (4 * s j < k ∧ k % 2 = 1)) :
      Good M N m (own M N m t s) (2 * k + 1) (14 * j + b) ∧
        Good M N m (own M N m t s) (2 * k + 3) (14 * j + b) := by
    obtain ⟨h₁, h₂⟩ := own_line_link (M := M) (N := N) (t := t) hj hb h
    exact good_link (u := 2 * k + 2) (v := 14 * j + b) (by omega) (by omega) (by omega) (by omega)
      h₁ h₂ (by omega) (by omega) (by unfold Free; omega) (by omega) (by omega)
  have hstrip (k e c : ℕ) (hk : 16 * k + e + 2 < 8 * N) (he : e = 2 ∨ e = 4 ∨ e = 6 ∨ e = 8)
      (hT : t (2 * k) = decide (e % 4 = 2)) (hc : c = 0 ∨ c = 14 * m + 2) :
      Good M N m (own M N m t s) (16 * k + e) c ∧
        Good M N m (own M N m t s) (16 * k + e + 2) c := by
    obtain ⟨h₁, h₂⟩ := own_strip_link (M := M) (s := s) hk he hT hc
    have hF : ¬ Free N m (16 * k + e + 1) c := by
      have h₃ : c % 14 = 0 ∨ c % 14 = 2 := by omega
      unfold Free
      omega
    exact good_link (u := 16 * k + e + 1) (v := c) (by omega) (by omega) (by omega) (by omega)
      h₁ h₂ (by omega) (by omega) hF (by omega) (by omega)
  -- the rung of a column
  have hdom (j b : ℕ) (hj : j < m) (hb : b = 2 ∨ b = 7) : Dom M N m (8 * s j + 1) (14 * j + b) := by
    obtain ⟨h₁, h₂, -⟩ := hs j hj
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rwa [show (8 * s j + 1) / 8 = s j by omega, show (14 * j + b) / 14 = j by omega]
  have hleft (j : ℕ) (hj : j < m) : Good M N m (own M N m t s) (8 * s j + 1) (14 * j + 1) ∧
      Good M N m (own M N m t s) (8 * s j + 1) (14 * j + 4) := by
    have hsj := (hs j hj).1
    have hd := hdom j 2 hj (.inl rfl)
    have e₁ : own M N m t s (8 * s j + 1) (14 * j + 1) = (16 * s j + 3, 28 * j + 6) :=
      own_line_rung hj (.inl rfl)
    have e₂ : own M N m t s (8 * s j + 1) (14 * j + 4) = (16 * s j + 3, 28 * j + 6) :=
      (own_rung_left hsj).trans (ite_eq_left rfl)
    exact ⟨⟨_, _, 8 * s j + 1, 14 * j + 4, 8 * s j + 1, 14 * j + 2, e₁, by omega, by omega,
        by omega, by omega, e₂, by omega, by omega, ⟨hd.not_free, by omega, .inl ⟨by omega, hd⟩⟩,
        .inl (by unfold Beside; omega)⟩,
      ⟨_, _, 8 * s j + 1, 14 * j + 1, 8 * s j + 1, 14 * j + 3, e₂, by omega, by omega,
        by omega, by omega, e₁, by omega, by omega,
        ⟨hd.not_free_succ, by omega, .inr (.inl ⟨by omega, by omega, hd⟩)⟩,
        .inl (by unfold Beside; omega)⟩⟩
  have hright (j : ℕ) (hj : j < m) : Good M N m (own M N m t s) (8 * s j + 1) (14 * j + 9) ∧
      Good M N m (own M N m t s) (8 * s j + 1) (14 * j + 6) := by
    have hsj := (hs j hj).1
    have hd := hdom j 7 hj (.inr rfl)
    have e₁ : own M N m t s (8 * s j + 1) (14 * j + 9) = (16 * s j + 3, 28 * j + 16) :=
      own_line_rung hj (.inr rfl)
    have e₂ : own M N m t s (8 * s j + 1) (14 * j + 6) = (16 * s j + 3, 28 * j + 16) :=
      (own_rung_right hsj).trans (ite_eq_left rfl)
    exact ⟨⟨_, _, 8 * s j + 1, 14 * j + 6, 8 * s j + 1, 14 * j + 8, e₁, by omega, by omega,
        by omega, by omega, e₂, by omega, by omega,
        ⟨hd.not_free_succ, by omega, .inr (.inl ⟨by omega, by omega, hd⟩)⟩,
        .inl (by unfold Beside; omega)⟩,
      ⟨_, _, 8 * s j + 1, 14 * j + 9, 8 * s j + 1, 14 * j + 7, e₂, by omega, by omega,
        by omega, by omega, e₁, by omega, by omega, ⟨hd.not_free, by omega, .inl ⟨by omega, hd⟩⟩,
        .inl (by unfold Beside; omega)⟩⟩
  -- the middle of a tile
  have hmid (i j : ℕ) (hi : i < N) (hj : j < m) (h : s j ≠ i) :
      Good M N m (own M N m t s) (8 * i + 1) (14 * j + 4) ∧
        Good M N m (own M N m t s) (8 * i + 1) (14 * j + 6) :=
    good_link (u := 8 * i + 1) (v := 14 * j + 5) (by omega) (by omega) (by omega) (by omega)
      ((own_rung_left hi).trans (ite_eq_right h)) ((own_rung_right hi).trans (ite_eq_right h))
      (by omega) (by omega) (by unfold Free; omega) (by omega) (by omega)
  have hfour (i j : ℕ) (hi : i < N) (hj : j < m) (h : ¬ t i = true) :
      Good M N m (own M N m t s) (8 * i + 2) (14 * j + 4) ∧
        Good M N m (own M N m t s) (8 * i) (14 * j + 6) := by
    have hne : s j ≠ i := fun he => h (he ▸ (hs j hj).2.2)
    have e₁ := (own_wire_left (M := M) (m := m) (t := t) (s := s) (j := j) hi).trans
      (ite_eq_right h)
    have e₂ := (own_wire_right (M := M) (m := m) (t := t) (s := s) (j := j) hi).trans
      (ite_eq_right h)
    have e₃ := (own_rung_left (M := M) (m := m) (t := t) (s := s) (j := j) hi).trans
      (ite_eq_right hne)
    have e₄ := (own_rung_right (M := M) (m := m) (t := t) (s := s) (j := j) hi).trans
      (ite_eq_right hne)
    have hcore : Core M N m (8 * i + 1) (14 * j + 5) (16 * i + 3) (28 * j + 11) :=
      core_single (by unfold Free; omega) (by omega) (by omega) (by omega)
    exact ⟨⟨_, _, 8 * i, 14 * j + 6, 8 * i + 1, 14 * j + 5, e₁, by omega, by omega, by omega,
        by omega, e₂, by omega, by omega, hcore, .inr ⟨by omega, by omega, 8 * i + 1, 14 * j + 4,
          by omega, by omega, by omega, .inl ⟨by omega, .inl ⟨by omega, by omega⟩⟩,
          by unfold Beside; omega, e₃⟩⟩,
      ⟨_, _, 8 * i + 2, 14 * j + 4, 8 * i + 1, 14 * j + 5, e₂, by omega, by omega, by omega,
        by omega, e₁, by omega, by omega, hcore, .inr ⟨by omega, by omega, 8 * i + 1, 14 * j + 6,
          by omega, by omega, by omega, .inl ⟨by omega, .inl ⟨by omega, by omega⟩⟩,
          by unfold Beside; omega, e₄⟩⟩⟩
  rcases free_cases hr hc hF with ⟨i, j, hi, hj, h⟩ | ⟨k, j, b, hk, hj, hb, rfl, rfl⟩ |
    ⟨k, e, hk, he, rfl, hc'⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases h : s j = i
      · subst h; exact (hleft j hj).2
      · exact (hmid i j hi hj h).1
    · by_cases h : s j = i
      · subst h; exact (hright j hj).2
      · exact (hmid i j hi hj h).2
    · by_cases h : t i = true
      · exact (h₃ i j hi hj h).2
      · exact (hfour i j hi hj h).1
    · by_cases h : t i = true
      · exact (h₇ i j hi hj h).1
      · exact (hfour i j hi hj h).2
    · by_cases h : t i = true
      · exact (h₁₃ i j hi hj h).2
      · exact (hbd i (j + 1) hi hj (by simpa using h)).1
    · by_cases h : t i = true
      · exact (h₃ i j hi hj h).1
      · exact (hbd i j hi hj.le (by simpa using h)).2
    · by_cases h : t i = true
      · exact (h₇ i j hi hj h).2
      · exact (h₉ i j hi hj h).1
    · by_cases h : t i = true
      · exact (h₁₀ i j hi hj h).1
      · exact (h₉ i j hi hj h).2
    · by_cases h : t i = true
      · exact (h₁₀ i j hi hj h).2
      · exact (h₁₁ i j hi hj h).1
    · by_cases h : t i = true
      · exact (h₁₃ i j hi hj h).1
      · exact (h₁₁ i j hi hj h).2
  · have hsj := (hs j hj).1
    rcases Nat.lt_trichotomy k (4 * s j) with h | h | h
    · rcases Nat.mod_two_eq_zero_or_one k with h₂ | h₂
      · exact (hline k j b (by omega) hj hb (.inl ⟨h, h₂⟩)).1
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact (hline k j b (by omega) hj hb (.inl ⟨by omega, by omega⟩)).2
    · subst h
      rw [show 2 * (4 * s j) + 1 = 8 * s j + 1 by omega]
      rcases hb with rfl | rfl
      · exact (hleft j hj).1
      · exact (hright j hj).1
    · rcases Nat.mod_two_eq_zero_or_one k with h₂ | h₂
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact (hline k j b (by omega) hj hb (.inr ⟨by omega, by omega⟩)).2
      · exact (hline k j b (by omega) hj hb (.inr ⟨h, h₂⟩)).1
  · have hodd := ht k (by omega)
    cases hT : t (2 * k) with
    | true =>
      rw [hT] at hodd
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact (hstrip k 2 c (by omega) (by omega) hT hc').1
      · exact (hstrip k 2 c (by omega) (by omega) hT hc').2
      · exact (hstrip k 6 c (by omega) (by omega) hT hc').1
      · exact (hstrip k 6 c (by omega) (by omega) hT hc').2
      · rw [show 16 * k + 10 = 8 * (2 * k + 1) + 2 by omega]
        rcases hc' with rfl | rfl
        · exact (hbd (2 * k + 1) 0 (by omega) (by omega) hodd).1
        · exact (hbd (2 * k + 1) m (by omega) le_rfl hodd).2
    | false =>
      rcases he with rfl | rfl | rfl | rfl | rfl
      · rw [show 16 * k + 2 = 8 * (2 * k) + 2 by omega]
        rcases hc' with rfl | rfl
        · exact (hbd (2 * k) 0 (by omega) (by omega) hT).1
        · exact (hbd (2 * k) m (by omega) le_rfl hT).2
      · exact (hstrip k 4 c (by omega) (by omega) hT hc').1
      · exact (hstrip k 4 c (by omega) (by omega) hT hc').2
      · exact (hstrip k 8 c (by omega) (by omega) hT hc').1
      · exact (hstrip k 8 c (by omega) (by omega) hT hc').2

end

/- **A selection of rows solves the puzzle.** If `t` selects exactly one of the rows `2 * k` and
`2 * k + 1` for each `k < n`, and every column `j < m` has a true entry of `M` in a selected row,
then the puzzle of `M` with `2 * n` rows and `m` columns has a solution. -/
theorem feasible_of_rows {M : ℕ → ℕ → Bool} {n m : ℕ} (t : ℕ → Bool)
    (ht : ∀ k < n, t (2 * k + 1) = !t (2 * k))
    (hs : ∀ j < m, ∃ i < 2 * n, M i j = true ∧ t i = true) :
    SpiralGalaxiesFeasible (puzzle M (2 * n) m) := by
  choose! s hs using hs
  exact feasible_of_good (t := t) (s := s) fun r c hr hc hF => good_own rfl ht hs hr hc hF

end MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies.MatrixPuzzle
