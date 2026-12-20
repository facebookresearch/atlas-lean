/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwoMemNP

/-!
# Tests for register sufficiency with at most two operands
-/

namespace CSLibExtTest.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwo

-- The first operand must survive the second step; neither is an output.
example : registerSufficiencyOutDegreeTwoDec (bitEncode (3, [(2, 0), (2, 1)], 2)) = true := by
  classical
  simp only [registerSufficiencyOutDegreeTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
  apply check_sound (c := (2, 1, [0, 1], [(0, 0, [0]), (1, 1, [0, 1]), (2, 2, [2])]))
  unfold Check Degree RowsOK
  decide

-- Omitting the first operand from the live list does not make one register sufficient.
example : ¬ Check (3, [(2, 0), (2, 1)], 1)
    (2, 1, [0, 1], [(0, 0, [0]), (1, 1, [1]), (2, 2, [2])]) := by
  unfold Check Degree RowsOK
  decide

-- An edgeless graph can use an empty row list even with a large binary vertex count.
example : Check (2 ^ 40, [], 2 ^ 40) (0, 2 ^ 40, [], []) := by
  unfold Check Degree RowsOK
  decide

-- Isolated vertices still count towards the final register bound.
example : registerSufficiencyOutDegreeTwoDec (bitEncode (3, ([] : List (ℕ × ℕ)), 2)) = false := by
  classical
  have h : ¬ ∃ c, Check (3, [], 2) c := by
    rintro ⟨⟨d, f, D, R⟩, hc⟩
    simp only [Check, List.not_mem_nil, false_and, exists_false] at hc
    have hd : D = [] := List.eq_nil_iff_forall_not_mem.mpr fun u hu => hc.2.2.2.2.2.2.2.1 u hu
    simp [hd] at hc
    omega
  have hf : ¬ (WellFormed (3, [], 2) ∧
      MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency.RegisterSufficiencyFeasible
        (3, [], 2)) := by
    rintro ⟨hw, hf⟩
    obtain ⟨c, hc, -⟩ := check_complete hw hf
    exact h ⟨c, hc⟩
  simp only [registerSufficiencyOutDegreeTwoDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact hf

-- A third operand violates the degree restriction even with ample space.
example : ¬ Degree [(3, 0), (3, 1), (3, 2)] := by unfold Degree; decide

example : registerSufficiencyOutDegreeTwoDec ∈ Cslib.Complexity.NP :=
  registerSufficiencyOutDegreeTwo_mem_NP

end CSLibExtTest.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwoMemNP
