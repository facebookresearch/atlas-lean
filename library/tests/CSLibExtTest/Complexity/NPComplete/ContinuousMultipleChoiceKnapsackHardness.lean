/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.ThreeSatCorrect

namespace MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack

open Cslib.CookLevin

-- The public reduction transfers hardness in the required direction.
example : Cslib.Complexity.NPHard continuousMultipleChoiceKnapsackDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_continuousMultipleChoiceKnapsack

-- The same map distinguishes malformed input, the empty conjunction and a single empty clause.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    continuousMultipleChoiceKnapsackDec (f []) = false ∧
    continuousMultipleChoiceKnapsackDec (f (encodeCNF [])) = true ∧
    continuousMultipleChoiceKnapsackDec (f (encodeCNF [[]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_continuousMultipleChoiceKnapsack
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · have hempty : [] ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      exact Cslib.Complexity.Karp.encodeCNF_ne_nil φ he
    simp [← h, satDec, hempty]
  · rw [← h, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    simp [CNFSat]

end MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack
