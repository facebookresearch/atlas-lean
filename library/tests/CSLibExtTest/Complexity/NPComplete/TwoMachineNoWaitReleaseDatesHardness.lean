/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineNoWaitReleaseDatesHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests of the reduction from SAT to two-machine no-wait flow shop with release dates -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineNoWaitReleaseDates

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The reduction goes in the direction that makes the scheduling problem NP-hard.
example : Cslib.Complexity.NPHard twoMachineNoWaitReleaseDatesDec :=
  .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_twoMachineNoWaitReleaseDates

-- One polynomial-time map sends the satisfiable formula `(¬x₀ ∨ x₁) ∧ x₀` to an accepted bit
-- string, and the contradiction `¬x₀ ∧ x₀` and a truncated code of a formula to rejected ones.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    twoMachineNoWaitReleaseDatesDec (f (encodeCNF [[(0, false), (1, true)], [(0, true)]])) = true ∧
    twoMachineNoWaitReleaseDatesDec (f (encodeCNF [[(0, false)], [(0, true)]])) = false ∧
    twoMachineNoWaitReleaseDatesDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoMachineNoWaitReleaseDates
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.TwoMachineNoWaitReleaseDates
