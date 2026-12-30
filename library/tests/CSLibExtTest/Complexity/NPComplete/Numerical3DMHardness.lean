/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.Numerical3DMHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete.Numerical3DM

open Cslib.CookLevin (encodeCNF)
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.Numerical3DM
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

-- Each complemented target keeps its original index.
example : reduce ([1, 4], [2, 3], [4, 6]) = ([6, 4], [1, 4], [2, 3], 10) := by decide
example : reduce ([], [], []) = ([], [], [], 0) := by decide

-- A zero complement is valid, but zero input sizes and length mismatches are not.
example : reduce ([1], [2], [3]) = ([0], [1], [2], 3) := by decide
example : ¬ WellFormed (reduce ([0], [2], [2])) := by unfold WellFormed; decide
example : ¬ WellFormed (reduce ([1], [2], [3, 3])) := by unfold WellFormed; decide

-- The empty formula is satisfiable. A formula with an empty clause and a malformed input fail.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    numerical3DMDec (f (encodeCNF [])) = true ∧
    numerical3DMDec (f (encodeCNF [[]])) = false ∧
    numerical3DMDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_numerical3DM
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.Numerical3DM
