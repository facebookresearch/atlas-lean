/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SpiralGalaxies.Board

/-!
# The Spiral Galaxies puzzle of a Boolean matrix

For numbers `N` of rows and `m` of columns and a Boolean matrix `M`, `puzzle M N m` is a Spiral
Galaxies puzzle on `8 * N + 2` rows and `14 * m + 3` columns of cells. Tile `(i, j)`, made of the
cells `(8 * i + a, 14 * j + b)` with `a < 8` and `b < 14`, reads the entry `M i j`.

* `Free`: the free cells, which touch no centre.
* `Dom`: the pairs of side-adjacent cells sharing a centre, two in each tile whose entry is true.
* `Core`: the centre to which a cell that is not free belongs, its midpoint or the midpoint of the
  side that it shares with the other cell of its pair.
* `mark`: the points of the doubled lattice that carry a centre.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies.MatrixPuzzle

/- The free cells of the puzzle with `N` rows and `m` columns of tiles: they touch no centre. -/
def Free (N m r c : ℕ) : Prop :=
  (r < 8 * N ∧
    ((r % 8 = 1 ∧ (c % 14 = 4 ∨ c % 14 = 6)) ∨
      (r % 8 = 2 ∧ (c % 14 = 0 ∨ c % 14 = 2 ∨ c % 14 = 4 ∨ c % 14 = 10 ∨ c % 14 = 12)) ∨
      (r % 8 = 0 ∧ (c % 14 = 6 ∨ c % 14 = 8 ∨ c % 14 = 10)) ∨
      ((c = 0 ∨ c = 14 * m + 2) ∧ (r % 16 = 4 ∨ r % 16 = 6 ∨ r % 16 = 8)))) ∨
  (r % 2 = 1 ∧ (c % 14 = 1 ∨ c % 14 = 9) ∧ c < 14 * m)

instance (N m r c : ℕ) : Decidable (Free N m r c) := by unfold Free; infer_instance

/- The cell `(r, c)` and its right neighbour share a centre at the midpoint of their common side.
This happens twice in each tile whose entry in `M` is true. -/
def Dom (M : ℕ → ℕ → Bool) (N m r c : ℕ) : Prop :=
  r < 8 * N ∧ r % 8 = 1 ∧ c < 14 * m ∧ (c % 14 = 2 ∨ c % 14 = 7) ∧ M (r / 8) (c / 14) = true

instance (M : ℕ → ℕ → Bool) (N m r c : ℕ) : Decidable (Dom M N m r c) := by
  unfold Dom; infer_instance

/- The point `(a, b)` of the doubled lattice is the centre to which the cell `(r, c)`, which is
not free, belongs. -/
def Core (M : ℕ → ℕ → Bool) (N m r c a b : ℕ) : Prop :=
  ¬ Free N m r c ∧ a = 2 * r + 1 ∧
    ((b = 2 * c + 2 ∧ Dom M N m r c) ∨ (b = 2 * c ∧ 1 ≤ c ∧ Dom M N m r (c - 1)) ∨
      (b = 2 * c + 1 ∧ ¬ Dom M N m r c ∧ ¬ (1 ≤ c ∧ Dom M N m r (c - 1))))

/- The points of the doubled lattice that carry a centre. -/
def mark (M : ℕ → ℕ → Bool) (N m a b : ℕ) : Bool :=
  decide (a % 2 = 1 ∧
    ((b % 2 = 1 ∧ ¬ Free N m (a / 2) (b / 2) ∧ ¬ Dom M N m (a / 2) (b / 2) ∧
        ¬ (1 ≤ b / 2 ∧ Dom M N m (a / 2) (b / 2 - 1))) ∨
      (b % 2 = 0 ∧ 2 ≤ b ∧ Dom M N m (a / 2) (b / 2 - 1))))

/- The puzzle of the matrix `M` with `N` rows and `m` columns. -/
def puzzle (M : ℕ → ℕ → Bool) (N m : ℕ) : SpiralGalaxiesInstance :=
  board (8 * N + 2) (14 * m + 3) (mark M N m)

variable {M : ℕ → ℕ → Bool} {N m r c a b : ℕ}

theorem Dom.not_free (h : Dom M N m r c) : ¬ Free N m r c := by
  unfold Dom at h; unfold Free; omega

theorem Dom.not_free_succ (h : Dom M N m r c) : ¬ Free N m r (c + 1) := by
  unfold Dom at h; unfold Free; omega

theorem Dom.lt (h : Dom M N m r c) : r < 8 * N + 2 ∧ c + 1 < 14 * m + 3 := by
  unfold Dom at h; omega

/- A cell that is not free belongs to a centre. -/
theorem exists_core (h : ¬ Free N m r c) : ∃ b, Core M N m r c (2 * r + 1) b := by
  by_cases h₁ : Dom M N m r c
  · exact ⟨_, h, rfl, .inl ⟨rfl, h₁⟩⟩
  by_cases h₂ : 1 ≤ c ∧ Dom M N m r (c - 1)
  · exact ⟨_, h, rfl, .inr (.inl ⟨rfl, h₂⟩)⟩
  · exact ⟨_, h, rfl, .inr (.inr ⟨rfl, h₁, h₂⟩)⟩

/- The centre to which a cell belongs is a marked point touching the cell. -/
theorem Core.mark (h : Core M N m r c a b) : mark M N m a b = true ∧ Touches r c a b := by
  obtain ⟨hf, rfl, ⟨rfl, h⟩ | ⟨rfl, hc, h⟩ | ⟨rfl, h, h'⟩⟩ := h
  · have h₁ : (2 * r + 1) / 2 = r := by omega
    have h₂ : (2 * c + 2) / 2 - 1 = c := by omega
    refine ⟨decide_eq_true ⟨by omega, .inr ⟨by omega, by omega, ?_⟩⟩, ?_⟩
    · rwa [h₁, h₂]
    · unfold Touches; omega
  · have h₁ : (2 * r + 1) / 2 = r := by omega
    have h₂ : 2 * c / 2 - 1 = c - 1 := by omega
    refine ⟨decide_eq_true ⟨by omega, .inr ⟨by omega, by omega, ?_⟩⟩, ?_⟩
    · rwa [h₁, h₂]
    · unfold Touches; omega
  · have h₁ : (2 * r + 1) / 2 = r := by omega
    have h₂ : (2 * c + 1) / 2 = c := by omega
    refine ⟨decide_eq_true ⟨by omega, .inl ⟨by omega, ?_⟩⟩, ?_⟩
    · rw [h₁, h₂]; exact ⟨hf, h, h'⟩
    · unfold Touches; omega

/- Every cell touching a marked point belongs to it. -/
theorem core_of_touches (h : mark M N m a b = true) (ht : Touches r c a b) :
    Core M N m r c a b := by
  obtain ⟨ha, ⟨hb, hf, h, h'⟩ | ⟨hb, hb', h⟩⟩ := of_decide_eq_true h
  · unfold Touches at ht
    obtain rfl : r = a / 2 := by omega
    obtain rfl : c = b / 2 := by omega
    exact ⟨hf, by omega, .inr (.inr ⟨by omega, h, h'⟩)⟩
  · unfold Touches at ht
    obtain rfl : r = a / 2 := by omega
    obtain rfl | hc : c = b / 2 - 1 ∨ c = b / 2 := by omega
    · exact ⟨h.not_free, by omega, .inl ⟨by omega, h⟩⟩
    · subst hc
      refine ⟨?_, by omega, .inr (.inl ⟨by omega, by omega, h⟩)⟩
      have := h.not_free_succ
      rwa [show b / 2 - 1 + 1 = b / 2 by omega] at this

/- A cell belongs to one centre only. -/
theorem Core.unique {a' b' : ℕ} (h : Core M N m r c a b) (h' : Core M N m r c a' b') :
    a = a' ∧ b = b' := by
  obtain ⟨-, rfl, h⟩ := h
  obtain ⟨-, rfl, h'⟩ := h'
  refine ⟨rfl, ?_⟩
  have key (h₁ : Dom M N m r c) (hc : 1 ≤ c) (h₂ : Dom M N m r (c - 1)) : False := by
    unfold Dom at h₁ h₂; omega
  rcases h with ⟨rfl, h⟩ | ⟨rfl, hc, h⟩ | ⟨rfl, h, h₀⟩ <;>
    rcases h' with ⟨rfl, h'⟩ | ⟨rfl, hc', h'⟩ | ⟨rfl, h', h₀'⟩ <;> first
    | rfl
    | exact (key h hc' h').elim
    | exact (key h' hc h).elim
    | exact (h' h).elim
    | exact (h h').elim
    | exact (h₀' ⟨hc, h⟩).elim
    | exact (h₀ ⟨hc', h'⟩).elim

/- The point reflection about a centre maps the cells of the centre to themselves. -/
theorem Core.mirror {r' c' : ℕ} (h : Core M N m r c a b) (hr : r' + r + 1 = a)
    (hc : c' + c + 1 = b) : Core M N m r' c' a b := by
  obtain ⟨hm, ht⟩ := h.mark
  obtain ⟨-, ha, hb⟩ := h
  exact core_of_touches hm (by unfold Touches at *; omega)

theorem mark_bounds (h : mark M N m a b = true) (hb : b ≤ 2 * (14 * m + 3)) :
    a % 2 = 1 ∧ 0 < b ∧ b < 2 * (14 * m + 3) := by
  obtain ⟨ha, ⟨hb', -⟩ | ⟨hb', hb₂, h⟩⟩ := of_decide_eq_true h
  · omega
  · have := h.lt; omega

end MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies.MatrixPuzzle
