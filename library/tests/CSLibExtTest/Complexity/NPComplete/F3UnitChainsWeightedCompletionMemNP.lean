/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletionMemNP

/-!
# Tests for the weighted completion certificate

The arithmetic check is separate from the question of meeting all the proposed deadlines.
-/

namespace CSLibExtTest.Complexity.NPComplete.F3UnitChainsWeightedCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletion

example : f3UnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  f3UnitChainsWeightedCompletion_mem_NP

private abbrev jobs (k : ℕ) : Input := ([2, 0, 3], [(0, 1)], k)

private abbrev table (last : ℕ) : Table :=
  ([3, 6, 8], [6, 0, last], [(2, 3), (0, 6), (3, 8)])

-- The zero-weight job still needs a deadline. Equality with the budget is allowed.
example : check (bitEncode (jobs 30)) (bitEncode (table 24)) = true := by
  rw [check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Valid
  decide

example : check (bitEncode (jobs 29)) (bitEncode (table 24)) = false := by
  rw [← Bool.not_eq_true, check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Valid
  decide

-- A smaller reported product cannot compensate for the budget shortfall.
example : check (bitEncode (jobs 29)) (bitEncode (table 23)) = false := by
  rw [← Bool.not_eq_true, check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Valid
  decide

-- The noncanonical binary payload [false] decodes to 2, just like [false, true].
example : check (delimit (delimit [false]) ++ bitEncode (([], 6) : Rows × ℕ))
    (bitEncode (([3], [6], [(2, 3)]) : Table)) = true := by
  have h : bitDecode (α := Input) (delimit (delimit [false]) ++ bitEncode (([], 6) : Rows × ℕ)) =
      some ([2], [], 6) := rfl
  rw [check_iff h (bitDecode_bitEncode _)]
  unfold Valid
  decide

-- Even an always-accepting inner test cannot use a witness exceeding its own bound.
example : verify 0 (fun _ => true) (bitEncode (jobs 30), delimit (bitEncode (table 24)) ++ [true]) =
    false := by
  simp [verify]

end CSLibExtTest.Complexity.NPComplete.F3UnitChainsWeightedCompletionMemNP
