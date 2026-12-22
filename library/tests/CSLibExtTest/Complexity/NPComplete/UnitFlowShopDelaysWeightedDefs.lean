/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitFlowShopDelaysWeightedDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopDelaysWeighted

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : UnitFlowShopDelaysWeightedInstance) :
    unitFlowShopDelaysWeightedDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitFlowShopDelaysWeightedFeasible i := by
  simp [unitFlowShopDelaysWeightedDec, bitDecode_bitEncode]

/-- One job with delay `1` and weight `1`, bound `K`. -/
private abbrev one (K : ℕ) : UnitFlowShopDelaysWeightedInstance := ([(1, 1)], K)

/-- Every instance is well formed. -/
example (i : UnitFlowShopDelaysWeightedInstance) : WellFormed i := trivial

/-- The job runs on `M₁` at `0`, waits the delay `1`, and completes on `M₂` at `3`. -/
private theorem one_three : UnitFlowShopDelaysWeightedFeasible (one 3) :=
  ⟨fun _ => 0, fun _ => 2, by decide, by decide, by decide, by decide⟩

/-- The delay keeps the completion at `3` or later. -/
private theorem one_two : ¬ UnitFlowShopDelaysWeightedFeasible (one 2) := by
  rintro ⟨s₁, s₂, -, -, hd, hK⟩
  have h := hd ⟨0, by decide⟩
  change s₁ _ + 1 + 1 ≤ s₂ _ at h
  change ∑ j : Fin 1, ((one 2).1.get j).2 * (s₂ j + 1) ≤ 2 at hK
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hK
  change 1 * (s₂ ⟨0, by decide⟩ + 1) ≤ 2 at hK
  omega

/-- A job of weight `0` costs nothing, whatever its delay. -/
example : UnitFlowShopDelaysWeightedFeasible ([(5, 0)], 0) :=
  ⟨fun _ => 0, fun _ => 6, by decide, by decide, by decide, by decide⟩

/-- Two jobs without delay share neither machine at once: completions `2` and `3`. -/
example : UnitFlowShopDelaysWeightedFeasible ([(0, 1), (0, 1)], 5) ∧
    ¬ UnitFlowShopDelaysWeightedFeasible ([(0, 1), (0, 1)], 4) := by
  refine ⟨⟨fun j => j.1, fun j => j.1 + 1, by decide, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨s₁, s₂, -, h₂, hd, hK⟩
  have d := h₂ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have o0 := hd ⟨0, by decide⟩
  have o1 := hd ⟨1, by decide⟩
  change s₁ _ + 1 + 0 ≤ s₂ _ at o0 o1
  change ∑ j : Fin 2, (([(0, 1), (0, 1)] : List (ℕ × ℕ)).get j).2 * (s₂ j + 1) ≤ 4 at hK
  rw [Fin.sum_univ_two] at hK
  change 1 * (s₂ ⟨0, by decide⟩ + 1) + 1 * (s₂ ⟨1, by decide⟩ + 1) ≤ 4 at hK
  omega

/-- The decision problem accepts `one 3` and rejects `one 2`. -/
example : unitFlowShopDelaysWeightedDec (bitEncode (one 3)) = true ∧
    unitFlowShopDelaysWeightedDec (bitEncode (one 2)) = false :=
  ⟨by simp [unitFlowShopDelaysWeightedDec, bitDecode_bitEncode, WellFormed, one_three],
    by simp [unitFlowShopDelaysWeightedDec, bitDecode_bitEncode, one_two]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitFlowShopDelaysWeightedDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopDelaysWeightedInstance) [true] = none := rfl
  simp [unitFlowShopDelaysWeightedDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopDelaysWeighted
