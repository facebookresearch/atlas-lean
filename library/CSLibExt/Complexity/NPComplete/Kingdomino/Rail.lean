/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Certificate

/-!
# Building the common rail

Place the first four dominoes radially about the tower. Extend the east ray in pairs before
each selector, reserving everything above that extension for this selector alone.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction

open Local

variable {B C : List PlacedCell} {a : ℤ}

/-- The column `a` is positive, `B` has an uncrowned cell of color zero at `(a, 0)`,
and every cell of `B` lies in column `a` or to its left. -/
def Front (B : List PlacedCell) (a : ℤ) :=
  0 < a ∧ ((a, 0), 0, 0) ∈ B ∧ ∀ c ∈ B, c.1.1 ≤ a

private theorem radial {x y : ℕ} {u v : ℤ × ℤ} (a : Side u v) (h : Side u tower)
    (hu : u ≠ tower) (hv : v ≠ tower) (hf : ∀ c ∈ B, c.1 ≠ u ∧ c.1 ≠ v) :
    Move B (tile x y) (B ++ [(u, x, x % 2), (v, y, y % 2)]) :=
  .put ⟨adj_of_step a, hu, hv, hf, .inl (.inl (adj_of_step h))⟩

/-- There exists a play of `start` from the empty board ending on a board `B` with `Fits B` and
`Front B 2`. -/
theorem beginRail : ∃ B, Plays [] start B ∧ Fits B ∧ Front B 2 := by
  let L : List Dot := [((1, 0), 1), ((2, 0), 0), ((-1, 0), 3), ((-2, 0), 2),
    ((0, 1), 5), ((0, 2), 4), ((0, -1), 7), ((0, -2), 6)]
  have p₁ := radial (B := []) (x := 1) (y := 0) (u := (1, 0)) (v := (2, 0))
    (by decide) (by decide) (by decide) (by decide) (by simp)
  let A : List PlacedCell := [((1, 0), 1, 1), ((2, 0), 0, 0)]
  have p₂ := radial (B := A) (x := 3) (y := 2) (u := (-1, 0)) (v := (-2, 0))
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let B := A ++ [((-1, 0), 3, 1), ((-2, 0), 2, 0)]
  have p₃ := radial (B := B) (x := 5) (y := 4) (u := (0, 1)) (v := (0, 2))
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let C := B ++ [((0, 1), 5, 1), ((0, 2), 4, 0)]
  have p₄ := radial (B := C) (x := 7) (y := 6) (u := (0, -1)) (v := (0, -2))
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  refine ⟨L.map (put 0), .cons p₁ (.cons p₂ (.cons p₃ (.cons p₄ .nil))),
    fits (by decide +kernel) _, ?_⟩
  unfold Front
  decide +kernel

/-- If `Front B a` and `Fits B` hold, there exists a play of `n` copies of `tile 0 0` from `B`
to a board `C` with `Fits C` and `Front C (a + 2 * n)`. For every `a < x ≤ a + 2 * n`, `C` has
an uncrowned cell of color zero at `(x, 0)`. All new cells have height zero. -/
theorem extendRail (h : Front B a) (g : Fits B) (n : ℕ) :
    ∃ C, Plays B (List.replicate n (tile 0 0)) C ∧ Fits C ∧ Front C (a + 2 * n) ∧
      (∀ x, a < x → x ≤ a + 2 * n → ((x, 0), 0, 0) ∈ C) ∧ Adds B C (fun u => u.2 = 0) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero]
    exact ⟨B, .nil, g, h, fun _ _ _ => by omega, fun _ hc => .inl hc⟩
  | succ n ih =>
    obtain ⟨M, p, gm, ⟨ha, top, bound⟩, cover, add⟩ := ih
    let b := a + 2 * (n : ℤ)
    have free (x : ℤ) (hx : b < x) : Free M (x, 0) := by
      refine ⟨by simp only [tower, ne_eq, Prod.mk.injEq]; omega, ?_⟩
      intro c hc e
      have le := bound c hc
      rw [e] at le
      exact (not_lt_of_ge le) hx
    have m := lay (y := 0) (show Occupied M 0 (b, 0) from ⟨0, top⟩)
      (free (b + 1) (by omega)) (free (b + 2) (by omega))
      (adj_of_step (by dsimp; omega)) (adj_of_step (by dsimp; omega))
    rw [List.replicate_succ', show a + 2 * ((n + 1 : ℕ) : ℤ) = b + 2 by unfold b; omega]
    refine ⟨_, p.thenPlay (.cons m .nil), gm.silent m rfl rfl,
      ⟨by omega, List.mem_append_right _ (.tail _ (.head _)), ?_⟩,
      ?_, add.trans (adds_pair rfl rfl)⟩
    · intro c hc
      rcases List.mem_append.mp hc with old | new
      · have := bound _ old; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at new
      rcases new with rfl | rfl <;> dsimp <;> omega
    · intro x hx he
      rcases (show x ≤ b ∨ x = b + 1 ∨ x = b + 2 by omega) with h | rfl | rfl
      · exact m.subset (cover _ hx h)
      · exact List.mem_append_right _ (.head _)
      · exact List.mem_append_right _ (.tail _ (.head _))

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction
