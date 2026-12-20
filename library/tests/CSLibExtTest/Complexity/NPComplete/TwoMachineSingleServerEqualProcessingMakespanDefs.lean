/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespan

open TwoMachineSingleServerUnitWeightedTardiness (IsSingleServerSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TwoMachineSingleServerEqualProcessingMakespanInstance) :
    twoMachineSingleServerEqualProcessingMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoMachineSingleServerEqualProcessingMakespanFeasible i := by
  simp [twoMachineSingleServerEqualProcessingMakespanDec, bitDecode_bitEncode]

/-- Common processing time `1` and two jobs with unit setups; bound `K`. -/
private abbrev two (K : ℕ) : TwoMachineSingleServerEqualProcessingMakespanInstance := (1, [1, 1], K)

/-- Job `0` is set up at `0` on machine `0` and job `1` at `1` on machine `1`, done by `2`
and `3`. -/
private theorem two_three_feasible :
    TwoMachineSingleServerEqualProcessingMakespanFeasible (two 3) := by
  refine ⟨fun j => if (j : ℕ) = 0 then 0 else 1, fun j => j, ?_, by decide⟩
  unfold IsSingleServerSchedule
  decide

/-- Makespan `2` needs both setups at time `0`, but the single server does one at a time. -/
private theorem two_two_infeasible :
    ¬ TwoMachineSingleServerEqualProcessingMakespanFeasible (two 2) := by
  rintro ⟨μ, t, ⟨hs, -⟩, hK⟩
  have h0 : t ⟨0, by decide⟩ + 1 + 1 ≤ 2 := hK ⟨0, by decide⟩
  have h1 : t ⟨1, by decide⟩ + 1 + 1 ≤ 2 := hK ⟨1, by decide⟩
  have hd := hs ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  rw [show t ⟨0, by decide⟩ = 0 by omega, show t ⟨1, by decide⟩ = 0 by omega] at hd
  revert hd
  decide

/-- The decision problem accepts the encoding of `two 3`. -/
example : twoMachineSingleServerEqualProcessingMakespanDec (bitEncode (two 3)) = true := by
  have hw : WellFormed (two 3) := by unfold WellFormed; decide
  simp [twoMachineSingleServerEqualProcessingMakespanDec, bitDecode_bitEncode, hw,
    two_three_feasible]

/-- It rejects the encoding of the well-formed instance `two 2`. -/
example : WellFormed (two 2) ∧
    twoMachineSingleServerEqualProcessingMakespanDec (bitEncode (two 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoMachineSingleServerEqualProcessingMakespanDec, bitDecode_bitEncode,
    two_two_infeasible]

/-- A setup of length `0` does not occupy the server: two such jobs start together on the two
machines. -/
example : TwoMachineSingleServerEqualProcessingMakespanFeasible (1, [0, 0], 1) := by
  refine ⟨fun j => if (j : ℕ) = 0 then 0 else 1, fun _ => 0, ?_, by decide⟩
  unfold IsSingleServerSchedule
  decide

/-- Malformed: processing time `0`. The feasibility predicate alone accepts the instance, so
`WellFormed` is what rejects it. -/
example : TwoMachineSingleServerEqualProcessingMakespanFeasible (0, [1], 1) ∧
    ¬ WellFormed ((0, [1], 1) : TwoMachineSingleServerEqualProcessingMakespanInstance) ∧
    twoMachineSingleServerEqualProcessingMakespanDec
      (bitEncode ((0, [1], 1) : TwoMachineSingleServerEqualProcessingMakespanInstance)) =
        false := by
  have hw : ¬ WellFormed ((0, [1], 1) : TwoMachineSingleServerEqualProcessingMakespanInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 0, by unfold IsSingleServerSchedule; decide, by decide⟩, hw, ?_⟩
  simp [twoMachineSingleServerEqualProcessingMakespanDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineSingleServerEqualProcessingMakespanDec [true] = false := by
  have h : bitDecode (α := TwoMachineSingleServerEqualProcessingMakespanInstance) [true] = none :=
    rfl
  simp [twoMachineSingleServerEqualProcessingMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerEqualProcessingMakespan
