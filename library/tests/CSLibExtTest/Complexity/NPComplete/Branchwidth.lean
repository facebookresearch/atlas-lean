/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.Branchwidth
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests of the SAT-to-BRANCHWIDTH reduction -/

namespace CSLibExtTest.Complexity.NPComplete.Branchwidth

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.Branchwidth

private def satisfiable : CNF := [[(0, true), (1, true)], [(0, false)], [(1, true)]]

private def contradictory : CNF := [[(0, true), (1, true)], [(0, false)], [(1, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    branchwidthDec (f (encodeCNF satisfiable)) = true ∧
    branchwidthDec (f (encodeCNF contradictory)) = false ∧
    branchwidthDec (f []) = false := by
  obtain ⟨f, hf, hr⟩ := satDec_polyManyOneRed_branchwidth
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hr, satDec_encodeCNF]
    exact ⟨fun x => decide (x = 1), by simp [satisfiable]⟩
  · rw [← hr, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    simp [contradictory] at ha
    grind
  · rw [← hr]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.Branchwidth
