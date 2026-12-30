/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.HamiltonianBook.Tents
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

namespace MathlibExt.GraphTheory.HamiltonianBook

-- Alternating intervals [0,2] and [1,3] force strict inequalities in opposite directions.
example : ∃ y : ℕ → ℝ, 2 * y 1 < y 0 + y 2 ∧ y 1 + y 3 < 2 * y 2 := by
  obtain ⟨y, h⟩ := exists_heights (fun i : Fin 2 => i.val) (fun i => i.val + 1)
    (fun i => i.val + 2) (fun i => i)
    (by intro i; omega) (by intros; omega) (by intros; omega)
  have h₀ := h 0
  have h₁ := h 1
  refine ⟨y, ?_, ?_⟩
  · norm_num [sub_pos] at h₀
    exact h₀
  · norm_num [sub_neg] at h₁
    exact h₁

end MathlibExt.GraphTheory.HamiltonianBook
