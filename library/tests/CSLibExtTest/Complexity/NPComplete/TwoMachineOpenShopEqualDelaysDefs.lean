/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays

open TwoMachineFlowShopTwoDelayValues (TwoMachineFlowShopTwoDelayValuesInstance)
open TwoMachineOpenShopTwoDelayValues (TwoMachineOpenShopTwoDelayValuesFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TwoMachineFlowShopTwoDelayValuesInstance) :
    twoMachineOpenShopEqualDelaysDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoMachineOpenShopTwoDelayValuesFeasible i := by
  simp [twoMachineOpenShopEqualDelaysDec, bitDecode_bitEncode]

/-- Common delay `0`, one job with unit operations; bound `K`. -/
private abbrev one (K : ℕ) : TwoMachineFlowShopTwoDelayValuesInstance := (0, 0, [(1, 1, 0)], K)

/-- `one K` is well-formed: both delay values are `0`, as is the job's delay. -/
private theorem one_wellFormed (K : ℕ) : WellFormed (one K) := by
  refine ⟨rfl, ?_⟩
  unfold TwoMachineFlowShopTwoDelayValues.WellFormed
  dsimp only
  decide

/-- The job runs on `M₁` during `[0, 1)` and on `M₂` during `[1, 2)`. -/
private theorem one_two_feasible : TwoMachineOpenShopTwoDelayValuesFeasible (one 2) :=
  ⟨fun _ => 0, fun _ => 1, by decide, by decide, by decide, by decide⟩

/-- Makespan `1` puts both operations of the job at time `0`, in either order a conflict. -/
private theorem one_one_infeasible : ¬ TwoMachineOpenShopTwoDelayValuesFeasible (one 1) := by
  rintro ⟨σ₁, σ₂, hK, -, -, hdel⟩
  have h1 : σ₁ 0 + 1 ≤ 1 ∧ σ₂ 0 + 1 ≤ 1 := hK 0 (by decide)
  have h2 : σ₁ 0 + 1 + 0 ≤ σ₂ 0 ∨ σ₂ 0 + 1 + 0 ≤ σ₁ 0 := hdel 0 (by decide)
  omega

/-- The decision problem accepts the encoding of `one 2`. -/
example : twoMachineOpenShopEqualDelaysDec (bitEncode (one 2)) = true := by
  simp [twoMachineOpenShopEqualDelaysDec, bitDecode_bitEncode, one_wellFormed, one_two_feasible]

/-- It rejects the encoding of the well-formed instance `one 1`. -/
example : WellFormed (one 1) ∧ twoMachineOpenShopEqualDelaysDec (bitEncode (one 1)) = false := by
  refine ⟨one_wellFormed 1, ?_⟩
  simp [twoMachineOpenShopEqualDelaysDec, bitDecode_bitEncode, one_one_infeasible]

/-- Malformed: different delay values `T₁ = 0` and `T₂ = 1`. The job's delay `0` is one of
them and a schedule exists, so the equality `T₁ = T₂` is what rejects the instance. -/
example : TwoMachineFlowShopTwoDelayValues.WellFormed (0, 1, [(1, 1, 0)], 2) ∧
    TwoMachineOpenShopTwoDelayValuesFeasible (0, 1, [(1, 1, 0)], 2) ∧
    ¬ WellFormed ((0, 1, [(1, 1, 0)], 2) : TwoMachineFlowShopTwoDelayValuesInstance) ∧
    twoMachineOpenShopEqualDelaysDec
      (bitEncode ((0, 1, [(1, 1, 0)], 2) : TwoMachineFlowShopTwoDelayValuesInstance)) =
        false := by
  have hw : ¬ WellFormed ((0, 1, [(1, 1, 0)], 2) : TwoMachineFlowShopTwoDelayValuesInstance) :=
    fun h => absurd h.1 (by decide)
  refine ⟨by unfold TwoMachineFlowShopTwoDelayValues.WellFormed; decide,
    ⟨fun _ => 0, fun _ => 1, by decide, by decide, by decide, by decide⟩, hw, ?_⟩
  simp [twoMachineOpenShopEqualDelaysDec, bitDecode_bitEncode, hw]

/-- Malformed: equal delay values `1`, but a job with delay `0`. -/
example : ¬ WellFormed ((1, 1, [(1, 1, 0)], 2) : TwoMachineFlowShopTwoDelayValuesInstance) :=
  fun h => absurd h.2 (by unfold TwoMachineFlowShopTwoDelayValues.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineOpenShopEqualDelaysDec [true] = false := by
  have h : bitDecode (α := TwoMachineFlowShopTwoDelayValuesInstance) [true] = none := rfl
  simp [twoMachineOpenShopEqualDelaysDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays
