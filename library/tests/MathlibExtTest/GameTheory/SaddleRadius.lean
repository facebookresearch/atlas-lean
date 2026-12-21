/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SaddleRadius
import Mathlib.Tactic

open MathlibExt.GameTheory.SaddleRadius Finset

namespace MathlibExtTest.SaddleRadius

-- In a one-cell game every matrix already has a saddle. A negative budget is never feasible.
example (v d : ℝ) : (∃ B : Unit → Unit → ℝ, (∀ u j, |B u j - v| ≤ d) ∧
    IsSaddlePointOn Set.univ Set.univ (Function.swap B) () ()) ↔ 0 ≤ d := by
  constructor
  · rintro ⟨B, h, _⟩; exact (abs_nonneg _).trans (h () ())
  · intro hd; refine ⟨fun _ _ => v, by simpa using hd, fun _ _ _ _ => le_rfl⟩

-- A fixed cell can need more repair than producing a saddle somewhere.
-- At (0,0) the column maximum is 3 but the row minimum is 0, so its own threshold is 3/2.
example (d : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A = !![0, 4; 3, 1]) :
    (∃ B : Fin 2 → Fin 2 → ℝ, (∀ u v, |B u v - A u v| ≤ d) ∧
      IsSaddlePointOn Set.univ Set.univ (Function.swap B) 0 0) ↔ 3 / 2 ≤ d := by
  apply (repair_cell_iff (fun u v => A u v) (0 : Fin 2) (0 : Fin 2) d).trans
  subst A
  have top : univ.sup' univ_nonempty
      (fun u : Fin 2 => (!![0, 4; 3, 1] : Matrix _ _ ℝ) u 0) = 3 := by
    apply le_antisymm
    · apply sup'_le; intro i _; fin_cases i <;> norm_num
    · simp
  have bot : univ.inf' univ_nonempty ((!![0, 4; 3, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0) = 0 := by
    apply le_antisymm
    · simp
    · apply le_inf'; intro i _; fin_cases i <;> norm_num
  rw [top, bot]; constructor <;> intro h <;> linarith

-- Table lookup, with one-based matrix coordinates translated explicitly.
example : let A : Matrix (Fin 5) (Fin 5) ℝ :=
      !![20, 1, 4, 3, 1; 2, 3, 8, 4, 4; 10, 8, 7, 6, 9; 5, 6, 1, 2, 2; 3, 7, 9, 1, 5]
    (IsSaddlePointOn Set.univ Set.univ (Function.swap A) 3 2) ∧
      ¬ IsSaddlePointOn Set.univ Set.univ (Function.swap A) 2 3 := by
  exact ⟨(five_by_five 2 3).1.mpr ⟨rfl, rfl⟩, fun h => by simpa using (five_by_five 3 2).1.mp h⟩

end MathlibExtTest.SaddleRadius
