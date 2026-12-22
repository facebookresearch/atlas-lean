/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxDStackThreeIsTheta

/-!
# Tests for the continuous Turán number of a three-layer stack
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxDStackThreeIsTheta

open MetaMathlibExt Set

private abbrev diagonal : Set (ℝ × ℝ) := (fun t : ℝ => (t, t)) '' Icc 0 2

private theorem diagonal_three_x :
    ∃ p ∈ diagonal, ∃ q ∈ diagonal, ∃ r ∈ diagonal, p.1 ≠ q.1 ∧ p.1 ≠ r.1 ∧ q.1 ≠ r.1 := by
  refine ⟨(0, 0), ⟨0, ?_, rfl⟩, (1, 1), ⟨1, ?_, rfl⟩, (2, 2), ⟨2, ?_, rfl⟩, ?_⟩ <;>
    norm_num

private theorem diagonal_linear :
    (fun n : ℝ => opx n diagonal) =O[Filter.atTop] (fun n : ℝ => n) := by
  apply (opx_increasing_graph_isTheta (a := 2) (b := 1) (f := id) (by norm_num)
    (strictMono_id.strictMonoOn _) ?_).1
  intro s _ t _ hst
  change (t - s) / (t - s) ≤ 1
  rw [div_self (sub_ne_zero.mpr hst.ne')]

private abbrev diagonalStack : Set (Fin 3 → ℝ) :=
  {v | (v 0, v 1) ∈ diagonal ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ v 2 = i * 2}

example : (fun n : ℝ => opxD 3 n diagonalStack) =O[Filter.atTop]
    (fun n : ℝ => n ^ (8 / 3 : ℝ)) :=
  (opxD_stack_three_isTheta diagonal_three_x diagonal_linear (c := 2) (by norm_num)).1

example : (fun n : ℝ => n ^ (8 / 3 : ℝ)) =O[Filter.atTop]
    (fun n : ℝ => opxD 3 n diagonalStack) :=
  (opxD_stack_three_isTheta diagonal_three_x diagonal_linear (c := 2) (by norm_num)).2

end MathlibExtTest.Combinatorics.ContinuousTuranOpxDStackThreeIsTheta
