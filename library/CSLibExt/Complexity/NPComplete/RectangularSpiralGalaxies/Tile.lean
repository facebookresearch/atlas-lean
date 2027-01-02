/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Notation

/-!
# The tile of a clause and a variable

A tile has `8` rows and `12` columns of cells, `(a, b)` with `a < 8` and `b < 12`; its free cells
(`tile μ a b`) lie on one colour of the checkerboard. A wire runs across the tile in its row `4` and
a line runs down the tile in its column `2`. When the entry `μ` is true, two more free cells let the
line change its state in the tile, provided that the wire carries the value true.

* `tile_sound`: in a pairing of the free cells, the wire leaves the tile in the state in which it
  enters it, and if the line enters the tile unpaired and leaves it paired, then `μ` holds and the
  wire carries true.
* `across`, `down` and `tile_cover`, `tile_row`, `tile_col`, `tile_top`, `tile_apart`: a pairing
  of the free cells for each state `t` of the wire and states `s₀`, `s₁` of the line above and
  below the tile that are `legal`.

Centres at the column `12` and at the row `8` belong to the next tile to the right and below.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Internal

/-- The free cells of a tile, row by row. -/
def shape (μ : Bool) : List (List ℕ) :=
  [[], [2, 4, 8, 10], [5, 7, 9], if μ then [4, 6, 8, 10] else [4, 10], [1, 3, 5, 9, 11],
    [2, 4, 8, 10], [3, 5, 9, 11], [2, 8]]

/-- The free cells of a tile whose entry is `μ`. -/
def tile (μ : Bool) (a b : ℕ) : Bool := decide (b ∈ (shape μ).getD a [])

/-- The centres in a tile that join the free cells on their left and on their right, when the wire
carries `t` and the line is in the state `s₀` above the tile and `s₁` below it. -/
def across (t s₀ s₁ μ : Bool) : ℕ → ℕ → Bool
  | 1, 3 => !s₀
  | 1, 9 => !s₁
  | 2, 6 | 4, 0 | 4, 12 => t
  | 2, 8 | 4, 2 => !t
  | 3, 5 => !s₀ && s₁
  | 3, 7 => μ && (s₀ || !s₁)
  | 4, 4 => t && s₁
  | 4, 10 => !t && s₁
  | 5, 3 | 5, 9 => s₁
  | 6, 4 => !t || s₁
  | 6, 10 => t || s₁
  | _, _ => false

/-- The centres in a tile that join the free cells above and below them, when the wire carries `t`
and the line is in the state `s₀` above the tile and `s₁` below it. -/
def down (t s₀ s₁ : Bool) : ℕ → ℕ → Bool
  | 0, 2 | 0, 8 | 2, 4 => s₀
  | 2, 8 => !s₀ && s₁
  | 2, 10 | 8, 2 | 8, 8 => s₁
  | 3, 5 => !t
  | 3, 9 => t
  | 4, 4 | 4, 10 | 6, 2 | 6, 8 => !s₁
  | 5, 3 | 5, 5 => t && !s₁
  | 5, 9 | 5, 11 => !t && !s₁
  | _, _ => false

/-- The states of the line above and below a tile fit together: the line can change its state only
from unpaired to paired, and only in a tile whose entry is true and whose wire carries true. -/
def legal (t s₀ s₁ μ : Bool) : Bool := if s₀ then s₁ else !s₁ || t && μ

theorem tile_bounds : ∀ μ : Bool, ∀ a < 8, ∀ b < 13, tile μ a b = true →
    1 ≤ a ∧ 1 ≤ b ∧ b < 12 ∧ (a + b) % 2 = 1 := by
  decide +kernel

theorem tile_cover : ∀ t s₀ s₁ μ : Bool, legal t s₀ s₁ μ = true →
    ∀ a < 8, ∀ b < 12, tile μ a b = true →
      (across t s₀ s₁ μ a (b - 1)).toNat + (across t s₀ s₁ μ a (b + 1)).toNat +
        (down t s₀ s₁ (a - 1) b).toNat + (down t s₀ s₁ (a + 1) b).toNat = 1 := by
  decide +kernel

theorem tile_row : ∀ t s₀ s₁ μ : Bool, legal t s₀ s₁ μ = true →
    ∀ a < 8, ∀ b < 12, across t s₀ s₁ μ a b = true →
      if b = 0 then a = 4 else tile μ a (b - 1) = true ∧ tile μ a (b + 1) = true := by
  decide +kernel

theorem tile_top : ∀ t s₀ s₁ : Bool, ∀ b < 12, down t s₀ s₁ 0 b = true →
    s₀ = true ∧ (b = 2 ∨ b = 8) := by
  decide +kernel

theorem tile_col : ∀ t s₀ s₁ μ : Bool, legal t s₀ s₁ μ = true →
    ∀ a < 8, ∀ b < 12, 1 ≤ a → down t s₀ s₁ a b = true →
      tile μ (a - 1) b = true ∧ tile μ (a + 1) b = true := by
  decide +kernel

theorem tile_apart : ∀ t s₀ s₁ μ : Bool, legal t s₀ s₁ μ = true →
    ∀ a < 8, ∀ b < 12, across t s₀ s₁ μ a b = true → down t s₀ s₁ a b = true → False := by
  decide +kernel

theorem tile_lt {μ : Bool} {a b : ℕ} (h : tile μ a b = true) : a < 8 ∧ b < 12 := by
  have h' := of_decide_eq_true h
  cases μ <;> rcases a with _ | _ | _ | _ | _ | _ | _ | _ | a <;> simp [shape] at h' <;> omega

theorem tile_col_zero : ∀ μ : Bool, ∀ a < 8, tile μ a 0 = false := by decide +kernel

theorem tile_row_zero : ∀ μ : Bool, ∀ b < 12, tile μ 0 b = false := by decide +kernel

theorem tile_col_one : ∀ μ : Bool, ∀ a < 8, tile μ a 1 = true → a = 4 := by decide +kernel

theorem tile_row_seven : ∀ μ : Bool, ∀ b < 12, tile μ 7 b = true → b = 2 ∨ b = 8 := by
  decide +kernel

theorem tile_ports : ∀ μ : Bool, tile μ 4 1 = true ∧ tile μ 4 11 = true ∧ tile μ 1 2 = true ∧
    tile μ 1 8 = true ∧ tile μ 7 2 = true ∧ tile μ 7 8 = true := by decide +kernel

theorem across_zero : ∀ t s₀ s₁ μ : Bool, ∀ a < 8, across t s₀ s₁ μ a 0 = (a == 4 && t) := by
  decide +kernel

theorem across_twelve : ∀ t s₀ s₁ μ : Bool, ∀ a < 8, across t s₀ s₁ μ a 12 = (a == 4 && t) := by
  decide +kernel

theorem down_zero : ∀ t s₀ s₁ : Bool, ∀ b < 12, down t s₀ s₁ 0 b = ((b == 2 || b == 8) && s₀) := by
  decide +kernel

theorem down_eight : ∀ t s₀ s₁ : Bool, ∀ b < 12, down t s₀ s₁ 8 b = ((b == 2 || b == 8) && s₁) := by
  decide +kernel

/-- The free cells of a tile on the wire of its row and on the first line of its column. -/
private def wires : List (ℕ × ℕ) :=
  [(4, 1), (4, 3), (6, 3), (6, 5), (4, 5), (2, 5), (2, 7), (2, 9), (4, 9), (6, 9), (6, 11), (4, 11),
    (1, 2), (1, 4), (3, 4), (5, 4), (5, 2), (7, 2)]

/-- **Soundness of a tile.** Let `X` join free cells of a tile on the left and on the right of a
centre and `Y` above and below it, every free cell of the tile in exactly one pair, where only the
row `4` joins cells across the right side, only the columns `2` and `8` join cells across the
top, and the centre `(3, 5)` does not join cells in both directions. Then the wire leaves the tile
in the state in which it enters it, and if the line of the column `2` enters the tile unpaired and
leaves it paired, then `μ` is true and the wire carries true. -/
theorem tile_sound {μ : Bool} {X Y : ℕ → ℕ → Bool}
    (cover : ∀ a < 8, ∀ b < 12, tile μ a b = true → (X a (b - 1)).toNat + (X a (b + 1)).toNat +
      (Y (a - 1) b).toNat + (Y (a + 1) b).toNat = 1)
    (row : ∀ a < 8, ∀ b < 13, X a b = true → (b = 0 ∨ tile μ a (b - 1) = true) ∧
      (b = 12 ∨ tile μ a (b + 1) = true) ∧ (b = 12 → a = 4))
    (col : ∀ a < 9, ∀ b < 12, Y a b = true → (a = 0 ∨ tile μ (a - 1) b = true) ∧
      (a = 8 ∨ tile μ (a + 1) b = true) ∧ (a = 0 → b = 2 ∨ b = 8))
    (apart : X 3 5 = true → Y 3 5 = true → False) :
    X 4 12 = X 4 0 ∧ (Y 0 2 = false → Y 8 2 = true → μ = true ∧ X 4 0 = true) := by
  -- a pair joins two free cells
  let X' (a b : ℕ) : Bool := (b == 0 || tile μ a (b - 1)) && (b == 12 || tile μ a (b + 1)) &&
    (b != 12 || a == 4) && X a b
  let Y' (a b : ℕ) : Bool := (a == 0 || tile μ (a - 1) b) && (a == 8 || tile μ (a + 1) b) &&
    (a != 0 || b == 2 || b == 8) && Y a b
  have hX {a b : ℕ} (ha : a < 8) (hb : b < 13) : X a b = X' a b := by
    have := row a ha b hb
    cases h : X a b
    · simp [X', h]
    · simp_all [X']
      omega
  have hY {a b : ℕ} (ha : a < 9) (hb : b < 12) : Y a b = Y' a b := by
    have := col a ha b hb
    cases h : Y a b
    · simp [Y', h]
    · simp_all [Y']
      omega
  have key : ∀ p ∈ wires, (X' p.1 (p.2 - 1)).toNat + (X' p.1 (p.2 + 1)).toNat +
      (Y' (p.1 - 1) p.2).toNat + (Y' (p.1 + 1) p.2).toNat = 1 := by
    intro p hp
    have hw : ∀ μ : Bool, ∀ p ∈ wires, p.1 < 8 ∧ p.2 < 12 ∧ tile μ p.1 p.2 = true := by
      decide +kernel
    obtain ⟨ha, hb, ht⟩ := hw μ p hp
    rw [← hX ha (by omega), ← hX ha (by omega), ← hY (by omega) hb, ← hY (by omega) hb]
    exact cover p.1 ha p.2 hb ht
  have bit : ∀ b c : Bool, b = c ↔ b.toNat = c.toNat := by decide
  have hb : ∀ b : Bool, b.toNat ≤ 1 := by decide
  have hap : (X 3 5).toNat + (Y 3 5).toNat ≤ 1 := by
    cases h₁ : X 3 5
    · cases Y 3 5 <;> decide
    · cases h₂ : Y 3 5
      · decide
      · exact (apart h₁ h₂).elim
  simp only [wires, List.forall_mem_cons] at key
  rw [bit (X 4 12), bit (Y 0 2), bit (Y 8 2), Bool.toNat_false, Bool.toNat_true]
  cases μ <;> simp only [X', Y', tile, shape] at key <;> simp at key
  all_goals
    have := hb (X 4 0)
    have := hb (X 4 2)
    have := hb (X 4 4)
    have := hb (X 6 4)
    have := hb (X 2 6)
    have := hb (X 2 8)
    have := hb (X 4 10)
    have := hb (X 6 10)
    have := hb (X 4 12)
    have := hb (X 1 3)
    have := hb (X 5 3)
    have := hb (X 3 5)
    have := hb (Y 5 3)
    have := hb (Y 5 5)
    have := hb (Y 3 5)
    have := hb (Y 3 9)
    have := hb (Y 5 9)
    have := hb (Y 5 11)
    have := hb (Y 0 2)
    have := hb (Y 2 4)
    have := hb (Y 4 4)
    have := hb (Y 6 2)
    have := hb (Y 8 2)
  · exact ⟨by omega, fun h₁ h₂ => by omega⟩
  · refine ⟨by omega, fun h₁ h₂ => ⟨rfl, ?_⟩⟩
    rw [bit, Bool.toNat_true]
    omega

end MetaMathlibExt.Complexity.NPComplete.RectangularSpiralGalaxies.Internal
