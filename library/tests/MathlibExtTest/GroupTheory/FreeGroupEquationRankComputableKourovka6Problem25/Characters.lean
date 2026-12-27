/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Characters

namespace MathlibExt.GroupTheory.WordCompression

example (r : ℕ) (h : r ∈ ranks []) : r = 0 := Nat.eq_zero_of_le_zero (rank_separates h).1

example : ∃ s ∈ ranks [], 0 ≤ s := by
  apply separates_rank (r := 0) (x := fun _ => 1) _ (fun _ => 1)
  · intro a b _
    exact Subsingleton.elim (α := Fin 1) a b
  · simp [← FreeGroup.one_eq_mk]

example (g : FreeGroup ℕ) :
    marked [(3, false), (3, true)] (fun _ => g) = Subgroup.closure {g} := by
  simp [marked]

end MathlibExt.GroupTheory.WordCompression
