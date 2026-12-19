/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletion

open MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan
  (SingleServerTwoMachinesEqualSetupMakespanInstance WellFormed IsSingleServerSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SingleServerTwoMachinesEqualSetupMakespanInstance) :
    singleServerTwoMachinesEqualSetupTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ SingleServerTwoMachinesEqualSetupTotalCompletionFeasible i := by
  simp [singleServerTwoMachinesEqualSetupTotalCompletionDec, bitDecode_bitEncode]

/-- Under a single-server schedule, two jobs with positive setup times start their setups at
different times. -/
private theorem server_ne {n m : ℕ} {s p : Fin n → ℕ} {μ : Fin n → Fin m} {t : Fin n → ℕ}
    (h : IsSingleServerSchedule s p μ t) (j k : Fin n) (hjk : j ≠ k) (hsj : 0 < s j)
    (hsk : 0 < s k) : t j ≠ t k := by
  intro heq
  exact Finset.disjoint_left.mp (h.1 j k hjk) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    (Finset.mem_Ico.mpr ⟨heq.ge, by omega⟩)

/-- Setup time `1`, two jobs of processing time `2`, and the bound `K`. -/
private abbrev two (K : ℕ) : SingleServerTwoMachinesEqualSetupMakespanInstance := (1, [2, 2], K)

/-- Setups at `0` and `1` on the two machines: completion times `3` and `4`. -/
private theorem two_seven_feasible :
    SingleServerTwoMachinesEqualSetupTotalCompletionFeasible (two 7) :=
  ⟨![0, 1], ![0, 1], by unfold IsSingleServerSchedule; decide, by decide⟩

/-- One setup starts at `1` or later, so the completion times sum to `7` or more. -/
private theorem two_six_infeasible :
    ¬ SingleServerTwoMachinesEqualSetupTotalCompletionFeasible (two 6) := by
  rintro ⟨μ, t, h, hs⟩
  have hne := server_ne h 0 1 (by decide) (by decide) (by decide)
  have hsum := (Finset.sum_le_sum_of_subset (f := fun j => t j + (two 6).1 + (two 6).2.1.get j)
    (Finset.subset_univ {0, 1})).trans hs
  rw [Finset.sum_pair (by decide)] at hsum
  change t 0 + 1 + 2 + (t 1 + 1 + 2) ≤ 6 at hsum
  omega

/-- The decision problem accepts the encoding of `two 7`. -/
example : singleServerTwoMachinesEqualSetupTotalCompletionDec (bitEncode (two 7)) = true := by
  simp [singleServerTwoMachinesEqualSetupTotalCompletionDec, bitDecode_bitEncode, WellFormed,
    two_seven_feasible]

/-- It rejects the encoding of `two 6`. -/
example : singleServerTwoMachinesEqualSetupTotalCompletionDec (bitEncode (two 6)) = false := by
  simp [singleServerTwoMachinesEqualSetupTotalCompletionDec, bitDecode_bitEncode,
    two_six_infeasible]

/-- Every instance is well formed. -/
example (i : SingleServerTwoMachinesEqualSetupMakespanInstance) : WellFormed i := trivial

/-- Both jobs on machine `0`, one after the other, give `3 + 6 = 9`. -/
example : SingleServerTwoMachinesEqualSetupTotalCompletionFeasible (two 9) :=
  ⟨![0, 0], ![0, 3], by unfold IsSingleServerSchedule; decide, by decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : singleServerTwoMachinesEqualSetupTotalCompletionDec [true] = false := by
  have h : bitDecode (α := SingleServerTwoMachinesEqualSetupMakespanInstance) [true] = none := rfl
  simp [singleServerTwoMachinesEqualSetupTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletion
