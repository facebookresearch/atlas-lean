/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion

open MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan
  (IsSingleServerSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SingleServerTwoMachinesEqualProcessingTotalCompletionInstance) :
    singleServerTwoMachinesEqualProcessingTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ SingleServerTwoMachinesEqualProcessingTotalCompletionFeasible i := by
  simp [singleServerTwoMachinesEqualProcessingTotalCompletionDec, bitDecode_bitEncode]

/-- Under a single-server schedule, two jobs with positive setup times start their setups at
different times. -/
private theorem server_ne {n m : ℕ} {s p : Fin n → ℕ} {μ : Fin n → Fin m} {t : Fin n → ℕ}
    (h : IsSingleServerSchedule s p μ t) (j k : Fin n) (hjk : j ≠ k) (hsj : 0 < s j)
    (hsk : 0 < s k) : t j ≠ t k := by
  intro heq
  exact Finset.disjoint_left.mp (h.1 j k hjk) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    (Finset.mem_Ico.mpr ⟨heq.ge, by omega⟩)

/-- Processing time `p`, two jobs of setup time `1`, and the bound `K`. -/
private abbrev two (p K : ℕ) : SingleServerTwoMachinesEqualProcessingTotalCompletionInstance :=
  (p, [1, 1], K)

/-- Setups at `0` and `1` on the two machines: completion times `2` and `3`. -/
private theorem two_five_feasible :
    SingleServerTwoMachinesEqualProcessingTotalCompletionFeasible (two 1 5) :=
  ⟨![0, 1], ![0, 1], by unfold IsSingleServerSchedule; decide, by decide⟩

/-- One setup starts at `1` or later, so the completion times sum to `5` or more. -/
private theorem two_four_infeasible :
    ¬ SingleServerTwoMachinesEqualProcessingTotalCompletionFeasible (two 1 4) := by
  rintro ⟨μ, t, h, hs⟩
  have hne := server_ne h 0 1 (by decide) (by decide) (by decide)
  have hsum := (Finset.sum_le_sum_of_subset
    (f := fun j => t j + (two 1 4).2.1.get j + (two 1 4).1) (Finset.subset_univ {0, 1})).trans hs
  rw [Finset.sum_pair (by decide)] at hsum
  change t 0 + 1 + 1 + (t 1 + 1 + 1) ≤ 4 at hsum
  omega

/-- The decision problem accepts the encoding of `two 1 5`. -/
example :
    singleServerTwoMachinesEqualProcessingTotalCompletionDec (bitEncode (two 1 5)) = true := by
  have hw : WellFormed (two 1 5) := by unfold WellFormed; decide
  simp [singleServerTwoMachinesEqualProcessingTotalCompletionDec, bitDecode_bitEncode, hw,
    two_five_feasible]

/-- It rejects the encoding of the well-formed instance `two 1 4`. -/
example : WellFormed (two 1 4) ∧
    singleServerTwoMachinesEqualProcessingTotalCompletionDec (bitEncode (two 1 4)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [singleServerTwoMachinesEqualProcessingTotalCompletionDec, bitDecode_bitEncode,
    two_four_infeasible]

/-- Malformed: processing time `0`. The feasibility predicate alone accepts the bound `3`. -/
example : SingleServerTwoMachinesEqualProcessingTotalCompletionFeasible (two 0 3) ∧
    ¬ WellFormed (two 0 3) ∧
    singleServerTwoMachinesEqualProcessingTotalCompletionDec (bitEncode (two 0 3)) = false := by
  have hw : ¬ WellFormed (two 0 3) := by unfold WellFormed; decide
  refine ⟨⟨![0, 1], ![0, 1], by unfold IsSingleServerSchedule; decide, by decide⟩, hw, ?_⟩
  simp [singleServerTwoMachinesEqualProcessingTotalCompletionDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : singleServerTwoMachinesEqualProcessingTotalCompletionDec [true] = false := by
  have h :
      bitDecode (α := SingleServerTwoMachinesEqualProcessingTotalCompletionInstance) [true] =
        none := rfl
  simp [singleServerTwoMachinesEqualProcessingTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion
