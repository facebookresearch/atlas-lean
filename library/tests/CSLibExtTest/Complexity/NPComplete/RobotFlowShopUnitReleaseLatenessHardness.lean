/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLatenessHardness

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness

open Cslib.CookLevin

example : Cslib.Complexity.PolyManyOneRed satDec robotFlowShopUnitReleaseLatenessDec :=
  satDec_polyManyOneRed_robotFlowShopUnitReleaseLateness

example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    robotFlowShopUnitReleaseLatenessDec (f (encodeCNF [])) = true ∧
    robotFlowShopUnitReleaseLatenessDec (f (encodeCNF [[]])) = false ∧
    robotFlowShopUnitReleaseLatenessDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_robotFlowShopUnitReleaseLateness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec]
    exact ite_eq_left ⟨[], rfl, fun _ => false, by simp⟩
  · rw [← h, satDec]
    apply ite_eq_right
    rintro ⟨φ, hφ, hs⟩
    obtain rfl := encodeCNF_injective hφ
    simp [CNFSat] at hs
  · rw [← h, satDec]
    apply ite_eq_right
    rintro ⟨φ, hφ, _⟩
    have hbad : decodeCNF [] = none := rfl
    have hdecode := congrArg decodeCNF hφ
    simp [hbad] at hdecode

#print axioms satDec_polyManyOneRed_robotFlowShopUnitReleaseLateness

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness
