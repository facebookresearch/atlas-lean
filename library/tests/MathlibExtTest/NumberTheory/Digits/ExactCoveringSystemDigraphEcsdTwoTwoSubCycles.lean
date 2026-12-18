/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTwoTwoSubCycles

/-! # Tests for cycles of `G(2n, 2n - a)` -/

namespace MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTwoTwoSubCycles

open MetaMathlibExt Relation

-- `G(2n, 2n - 3)` has a loop at `3`.
example : ecsdAdj ![2, 2] ![0, -((3 : ℕ) : ℤ)] 3 3 :=
  ((ecsd_two_two_sub_cycles 3 ⟨1, rfl⟩).1 3).mpr (Or.inr (by norm_num))

-- `G(2n, 2n - 3)` has no loop at `1`.
example : ¬ ecsdAdj ![2, 2] ![0, -((3 : ℕ) : ℤ)] 1 1 := by
  intro h
  have hb := ((ecsd_two_two_sub_cycles 3 ⟨1, rfl⟩).1 1).mp h
  norm_num at hb

-- The vertex `2` of `[0, 3]` is cyclic in `G(2n, 2n - 3)`.
example : TransGen (ecsdAdj ![2, 2] ![0, -((3 : ℕ) : ℤ)]) 2 2 :=
  ((ecsd_two_two_sub_cycles 3 ⟨1, rfl⟩).2.1 2).mpr ⟨by norm_num, by norm_num⟩

-- The vertex `4` lies outside `[0, 3]`, hence is not cyclic in `G(2n, 2n - 3)`.
example : ¬ TransGen (ecsdAdj ![2, 2] ![0, -((3 : ℕ) : ℤ)]) 4 4 := by
  intro h
  have hb := ((ecsd_two_two_sub_cycles 3 ⟨1, rfl⟩).2.1 4).mp h
  norm_num at hb

-- The vertex `-1` lies outside `[0, 3]`, hence is not cyclic in `G(2n, 2n - 3)`.
example : ¬ TransGen (ecsdAdj ![2, 2] ![0, -((3 : ℕ) : ℤ)]) (-1) (-1) := by
  intro h
  have hb := ((ecsd_two_two_sub_cycles 3 ⟨1, rfl⟩).2.1 (-1)).mp h
  norm_num at hb

-- The two-vertex cycle `(1, 2)` of `G(2n, 2n - 3)`.
private theorem cycle_one_two : IsDigraphCycle (ecsdAdj ![2, 2] ![0, -((3 : ℕ) : ℤ)]) [1, 2] := by
  rw [isDigraphCycle_pair, ecsdAdj_two, ecsdAdj_two]
  norm_num

-- Scaling by `3` turns it into the cycle `(3, 6)` of `G(2n, 2n - 9)`.
example : IsDigraphCycle (ecsdAdj ![2, 2] ![0, -((9 : ℕ) : ℤ)]) [3, 6] := by
  have h := ((ecsd_two_two_sub_cycles 9 ⟨4, rfl⟩).2.2.2.2.2 3 3 rfl [1, 2]).mp cycle_one_two
  simpa using h

-- A cycle with more than one vertex starts at a vertex strictly between `0` and `a`.
example : ∃ b : ℤ, 1 ≤ b ∧ b < ((3 : ℕ) : ℤ) ∧ [(1 : ℤ), 2] ~r
    (List.range (orderOf (2 : ZMod (3 / Int.gcd ((3 : ℕ) : ℤ) b)))).map
      fun k => (b * 2 ^ k) % ((3 : ℕ) : ℤ) :=
  (ecsd_two_two_sub_cycles 3 ⟨1, rfl⟩).2.2.2.2.1 [1, 2] cycle_one_two (by norm_num)

end MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdTwoTwoSubCycles
