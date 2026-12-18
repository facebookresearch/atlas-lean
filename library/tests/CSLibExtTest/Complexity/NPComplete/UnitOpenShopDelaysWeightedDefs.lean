/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopDelaysWeightedDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopDelaysWeighted

open UnitOpenShopTransportationDelays (IsUnitOpenShopScheduleWithDelays)
open UnitFlowShopDelaysWeighted (UnitFlowShopDelaysWeightedInstance WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : UnitFlowShopDelaysWeightedInstance) :
    unitOpenShopDelaysWeightedDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitOpenShopDelaysWeightedFeasible i := by
  simp [unitOpenShopDelaysWeightedDec, bitDecode_bitEncode]

open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open UnitFlowShopPrecedenceMakespan (Prec)

/-- One job with delay `1` and weight `1`, bound `K`. -/
private abbrev one (K : ℕ) : UnitFlowShopDelaysWeightedInstance := ([(1, 1)], K)

/-- Every instance is well formed. -/
example (i : UnitFlowShopDelaysWeightedInstance) : WellFormed i := trivial

/-- The operations run at `0` and, after the delay, at `2`, in either machine order. -/
private theorem one_three : UnitOpenShopDelaysWeightedFeasible (one 3) := by
  refine ⟨fun k _ => 2 * k.1, ⟨?_, by decide⟩, by decide⟩
  unfold IsUnitOpenShopSchedule Prec Function.Injective
  decide

/-- The reverse machine order also works: an open shop fixes no order. -/
example : UnitOpenShopDelaysWeightedFeasible (one 3) := by
  refine ⟨fun k _ => 2 - 2 * k.1, ⟨?_, by decide⟩, by decide⟩
  unfold IsUnitOpenShopSchedule Prec Function.Injective
  decide

/-- In either order the later operation starts at `2` or later. -/
private theorem one_two : ¬ UnitOpenShopDelaysWeightedFeasible (one 2) := by
  rintro ⟨σ, ⟨-, hd⟩, hK⟩
  have d := hd ⟨0, by decide⟩
  change σ 0 _ + 1 + 1 ≤ σ 1 _ ∨ σ 1 _ + 1 + 1 ≤ σ 0 _ at d
  change ∑ j : Fin 1, ((one 2).1.get j).2 * (max (σ 0 j) (σ 1 j) + 1) ≤ 2 at hK
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hK
  change 1 * (max (σ 0 ⟨0, by decide⟩) (σ 1 ⟨0, by decide⟩) + 1) ≤ 2 at hK
  omega

/-- A job of weight `0` costs nothing, whatever its delay. -/
example : UnitOpenShopDelaysWeightedFeasible ([(5, 0)], 0) := by
  refine ⟨fun k _ => 6 * k.1, ⟨?_, by decide⟩, by decide⟩
  unfold IsUnitOpenShopSchedule Prec Function.Injective
  decide

/-- The decision problem accepts `one 3` and rejects `one 2`. -/
example : unitOpenShopDelaysWeightedDec (bitEncode (one 3)) = true ∧
    unitOpenShopDelaysWeightedDec (bitEncode (one 2)) = false :=
  ⟨by simp [unitOpenShopDelaysWeightedDec, bitDecode_bitEncode, WellFormed, one_three],
    by simp [unitOpenShopDelaysWeightedDec, bitDecode_bitEncode, one_two]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitOpenShopDelaysWeightedDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopDelaysWeightedInstance) [true] = none := rfl
  simp [unitOpenShopDelaysWeightedDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopDelaysWeighted
