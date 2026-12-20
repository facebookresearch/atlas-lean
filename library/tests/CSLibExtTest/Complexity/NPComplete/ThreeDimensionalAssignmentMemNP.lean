/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck

/-! # The NP verifier on noncanonical input and on an incomplete frame -/

namespace CSLibExtTest.Complexity.NPComplete.ThreeDimensionalAssignmentMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment

private def table : List (List (List ℕ)) := [[[9, 1], [9, 9]], [[9, 9], [1, 9]]]
private def instance₂ : ThreeDimensionalAssignmentInstance := (2, 2, 2, table, 2)

-- Write the first dimension and the budget using the implicit high bit.
private def raw : List Bool :=
  delimit [false] ++ (delimit (bitEncode (2 : ℕ)) ++ (delimit (bitEncode (2 : ℕ)) ++
    (delimit (bitEncode table) ++ [false])))

example : raw ≠ bitEncode instance₂ := by decide

private theorem accepts : threeDimensionalAssignmentDec raw = true := by
  have hd : bitDecode (α := ThreeDimensionalAssignmentInstance) raw = some instance₂ := by
    have h₂ : bitDecode (α := ℕ) [false] = some 2 := rfl
    simp only [raw, ThreeDimensionalAssignmentInstance,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, h₂, bitDecode_bitEncode, Option.map_some, instance₂]
  simp only [threeDimensionalAssignmentDec, hd, decide_eq_true_eq]
  refine ⟨by unfold WellFormed instance₂ table; decide,
    ({(0, 0, 1), (1, 1, 0)} : Finset (Fin 2 × Fin 2 × Fin 2)), ?_, ?_, ?_, ?_⟩
  all_goals decide

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval raw.length ∧ R (raw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false) := by
  obtain ⟨p, R, hR, spec⟩ := threeDimensionalAssignment_mem_NP
  refine ⟨p, R, hR, (spec raw).mp accepts, fun w hw => ?_⟩
  by_contra! h
  have bad := (spec [true]).mpr ⟨w, hw, by simpa using h⟩
  have hd : bitDecode (α := ThreeDimensionalAssignmentInstance) [true] = none := by decide
  simp [threeDimensionalAssignmentDec, hd] at bad

end CSLibExtTest.Complexity.NPComplete.ThreeDimensionalAssignmentMemNP
