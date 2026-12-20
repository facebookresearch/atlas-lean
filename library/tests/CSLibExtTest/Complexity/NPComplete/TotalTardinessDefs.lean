/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TotalTardinessDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.TotalTardiness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TotalTardinessInstance) :
    totalTardinessDec (bitEncode i) = true ↔ TotalTardinessFeasible i := by
  simp [totalTardinessDec, bitDecode_bitEncode]

/-- Two jobs of length `2`, both due at `2`; bound `K`. -/
private abbrev twin (K : ℕ) : TotalTardinessInstance := ([(2, 2), (2, 2)], K)

/-- In the order `0, 1` the second job completes at `4`: total tardiness `2`. -/
private theorem twin_two_feasible : TotalTardinessFeasible (twin 2) :=
  ⟨[0, 1], List.Perm.refl _, by decide⟩

/-- Both orders of the two jobs have total tardiness `2`. -/
private theorem twin_one_infeasible : ¬ TotalTardinessFeasible (twin 1) := by
  rintro ⟨order, hp, hK⟩
  have hlen : order.length = 2 := by simpa using hp.length_eq
  rcases order with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hlen
  have ha : a < 2 := by simpa using hp.mem_iff.mp (by simp : a ∈ [a, b])
  have hb : b < 2 := by simpa using hp.mem_iff.mp (by simp : b ∈ [a, b])
  have hab : a ≠ b := by simpa using hp.nodup_iff.mpr List.nodup_range
  interval_cases a <;> interval_cases b
  · exact hab rfl
  · exact absurd hK (by decide)
  · exact absurd hK (by decide)
  · exact hab rfl

/-- The decision problem accepts the encoding of `twin 2`. -/
example : totalTardinessDec (bitEncode (twin 2)) = true := by
  simp [totalTardinessDec, bitDecode_bitEncode, twin_two_feasible]

/-- It rejects the encoding of `twin 1`. -/
example : totalTardinessDec (bitEncode (twin 1)) = false := by
  simp [totalTardinessDec, bitDecode_bitEncode, twin_one_infeasible]

/-- The order matters: for jobs `(2, 1)` and `(1, 3)`, running job `0` first gives tardiness
`1 + 0`, and running job `1` first gives `0 + 2`. -/
example : TotalTardinessValue [(2, 1), (1, 3)] [0, 1] = 1 ∧
    TotalTardinessValue [(2, 1), (1, 3)] [1, 0] = 2 := by
  decide

/-- An index past the job list reads as the job `(0, 0)`: it takes no time but, being due at
`0`, adds the elapsed time `1` as tardiness. -/
example : TotalTardinessValue [(1, 0)] [0, 5] = 2 := by decide

/-- The feasibility question ranges over permutations only: repeating job `0` has value `3`,
below the best order's `7`, but it is not an order of the two jobs. -/
example : TotalTardinessValue [(1, 0), (5, 0)] [0, 0] = 3 ∧
    TotalTardinessValue [(1, 0), (5, 0)] [0, 1] = 7 ∧
    ¬ ([0, 0] : List ℕ).Perm (List.range 2) := by
  decide

/-- There is no well-formedness condition: the instance with no jobs and bound `0` is
accepted. -/
example : totalTardinessDec (bitEncode (([], 0) : TotalTardinessInstance)) = true := by
  have hf : TotalTardinessFeasible ([], 0) := ⟨[], List.Perm.refl _, by decide⟩
  simp [totalTardinessDec, bitDecode_bitEncode, hf]

/-- A lone continuation bit is a truncated instance encoding. -/
example : totalTardinessDec [true] = false := by
  have h : bitDecode (α := TotalTardinessInstance) [true] = none := rfl
  simp [totalTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.TotalTardiness
