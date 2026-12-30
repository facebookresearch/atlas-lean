/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TotalLateWorkPartitionReduction

/-! # Tests for the PARTITION to total late work reduction -/

namespace MetaMathlibExt.Complexity.NPComplete.TotalLateWork

open BitstringEncoding

example : reduce (bitEncode ([1, 1] : List ℕ)) =
    bitEncode (([(3, 5), (2, 2), (2, 2)], 2) : TotalLateWorkInstance) := by decide

example : reduce (bitEncode ([0, 1] : List ℕ)) =
    bitEncode (([(2, 3), (2, 1)], 1) : TotalLateWorkInstance) := by decide

example : TotalLateWorkFeasible (gadget (2, [2, 2])) :=
  (feasible_gadget (2, [2, 2]) (by decide)).2 ⟨[2], by decide, rfl⟩

example : ¬ TotalLateWorkFeasible (gadget (1, [2])) := by
  rw [feasible_gadget (1, [2]) (by decide)]
  rintro ⟨s, hs, hsum⟩
  rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
  · simp [List.sublist_nil.mp hs] at hsum
  · simp [List.sublist_nil.mp hr] at hsum

-- The noncanonical numeral payload [false] decodes to 2 in the source codec.
example : reduce [true, false, false] =
    bitEncode (([(3, 5), (4, 2)], 2) : TotalLateWorkInstance) := by decide

-- An unfinished frame is rejected, not interpreted as the empty list.
example : totalLateWorkDec (reduce [true]) = false := by rfl

end MetaMathlibExt.Complexity.NPComplete.TotalLateWork
