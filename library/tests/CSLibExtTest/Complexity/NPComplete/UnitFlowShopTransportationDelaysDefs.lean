/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : UnitFlowShopTransportationDelaysInstance) :
    unitFlowShopTransportationDelaysDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitFlowShopTransportationDelaysFeasible i := by
  simp [unitFlowShopTransportationDelaysDec, bitDecode_bitEncode]

/-- `IsUnitFlowShopSchedule` unfolds to decidable conditions. -/
private theorem sched_iff {n : ℕ} (t : Fin n → ℕ) (σ : Fin 2 → Fin n → ℕ) :
    IsUnitFlowShopSchedule t σ ↔
      (∀ m, Function.Injective (σ m) ∧ ∀ a b, σ m b < σ m a → σ m b + 1 ≤ σ m a) ∧
        ∀ j, σ 0 j + 1 + t j ≤ σ 1 j :=
  Iff.rfl

/-- Every instance is well formed. -/
example (i : UnitFlowShopTransportationDelaysInstance) : WellFormed i := trivial

/-- One job with delay `1`: `M₁` at `0`, `M₂` at `2`, done at `3`. -/
private theorem one_three : UnitFlowShopTransportationDelaysFeasible ([1], 3) :=
  ⟨![![0], ![2]], by rw [sched_iff]; unfold Function.Injective delay; decide, by decide⟩

/-- The delay `1` keeps the job from finishing by `2`. -/
private theorem one_two : ¬ UnitFlowShopTransportationDelaysFeasible ([1], 2) := by
  rintro ⟨σ, hs, hK⟩
  rw [sched_iff] at hs
  have h := hs.2 ⟨0, by decide⟩
  have e := hK ⟨0, by decide⟩
  change σ 0 _ + 1 + 1 ≤ σ 1 _ at h
  change σ 1 _ + 1 ≤ 2 at e
  omega

/-- Two jobs without delay finish by `3` but not by `2`: machine `M₂` runs them in turn and the
first one starts there at `1`. -/
example : UnitFlowShopTransportationDelaysFeasible ([0, 0], 3) ∧
    ¬ UnitFlowShopTransportationDelaysFeasible ([0, 0], 2) := by
  refine ⟨⟨fun m j => j.1 + m.1, by rw [sched_iff]; unfold Function.Injective delay; decide,
    by decide⟩, ?_⟩
  rintro ⟨σ, hs, hK⟩
  rw [sched_iff] at hs
  have hne : σ 1 ⟨0, by decide⟩ ≠ σ 1 ⟨1, by decide⟩ :=
    fun h => absurd ((hs.1 1).1 h) (by decide)
  have o0 := hs.2 ⟨0, by decide⟩
  have o1 := hs.2 ⟨1, by decide⟩
  have e0 := hK ⟨0, by decide⟩
  have e1 := hK ⟨1, by decide⟩
  change σ 0 _ + 1 + 0 ≤ σ 1 _ at o0 o1
  change σ 1 _ + 1 ≤ 2 at e0 e1
  omega

/-- The decision problem accepts `([1], 3)` and rejects `([1], 2)`. -/
example : unitFlowShopTransportationDelaysDec (bitEncode (([1], 3) :
      UnitFlowShopTransportationDelaysInstance)) = true ∧
    unitFlowShopTransportationDelaysDec (bitEncode (([1], 2) :
      UnitFlowShopTransportationDelaysInstance)) = false :=
  ⟨by simp [unitFlowShopTransportationDelaysDec, bitDecode_bitEncode, WellFormed, one_three],
    by simp [unitFlowShopTransportationDelaysDec, bitDecode_bitEncode, one_two]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitFlowShopTransportationDelaysDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopTransportationDelaysInstance) [true] = none := rfl
  simp [unitFlowShopTransportationDelaysDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays
