/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCostHardness
import CSLibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCostMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the reduction from SAT to scheduling with fixed starts and two machine types
-/

namespace CSLibExtTest.Complexity.NPComplete.FixedStartTwoMachineTypesCostHardness

open Cslib.Complexity Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCost

/-- Membership in NP and the reduction are about the same decision problem. -/
example : NPComplete fixedStartTwoMachineTypesCostDec :=
  NPComplete.mk fixedStartTwoMachineTypesCost_mem_NP
    (NPHard.of_polyManyOneRed SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_fixedStartTwoMachineTypesCost)

/-- `x₀ ∨ x₁` and `¬ x₀`, satisfied only by `x₀` false and `x₁` true. -/
private def forced : CNF := [[(0, true), (1, true)], [(0, false)]]

/-- One polynomial-time map accepts the empty formula and `forced`, and rejects `forced` with the
clause `¬ x₁`, a formula with an empty clause and a bit string that encodes no formula. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    fixedStartTwoMachineTypesCostDec (f (encodeCNF [])) = true ∧
    fixedStartTwoMachineTypesCostDec (f (encodeCNF forced)) = true ∧
    fixedStartTwoMachineTypesCostDec (f (encodeCNF (forced ++ [[(1, false)]]))) = false ∧
    fixedStartTwoMachineTypesCostDec (f (encodeCNF [[]])) = false ∧
    fixedStartTwoMachineTypesCostDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_fixedStartTwoMachineTypesCost
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).2 ⟨fun _ => true, by simp⟩
  · exact (satDec_encodeCNF _).2 ⟨fun x => x == 1, by simp [forced]⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp [forced] at hv
    obtain ⟨⟨x, ⟨rfl, hx⟩ | ⟨rfl, hx⟩⟩, h₀, h₁⟩ := hv <;> simp_all
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.FixedStartTwoMachineTypesCostHardness
