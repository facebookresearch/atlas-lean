/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognitionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.Karp.ColorCorrect

/-! # Tests for the reduction from SAT to BALANCED 2-INTERVAL GRAPH RECOGNITION -/

namespace MetaMathlibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognition

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary

/-- The reduction gives NP-hardness. -/
example : NPHard balancedTwoIntervalGraphRecognitionDec :=
  .of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_balancedTwoIntervalGraphRecognition

/-- One polynomial-time map sends the empty formula to a yes-instance, and both a formula with an
empty clause and every string that encodes no formula to a no-instance. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    balancedTwoIntervalGraphRecognitionDec (f (encodeCNF [])) = true ∧
    balancedTwoIntervalGraphRecognitionDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → balancedTwoIntervalGraphRecognitionDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_balancedTwoIntervalGraphRecognition
  refine ⟨f, hf, ?_, ?_, fun x hx => ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · refine Bool.eq_false_iff.mpr fun hs => ?_
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    simpa using hv [] (by simp)
  · rw [Karp.satDec_eq_col3Dec_reduceCol, Karp.reduceCol, hx]
    exact Karp.col3Dec_noCol

end MetaMathlibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognition
