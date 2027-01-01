/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.PromiseConstraintSatisfaction

/-! # Tests for promise constraint satisfaction -/

namespace CSLibExtTest.TheoryOfComputation.PromiseConstraintSatisfaction

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.CSP MetaMathlibExt.Complexity.PCSP
open MetaMathlibExt.Complexity.NPComplete.GraphColoring

-- The reduction preserves polynomial time for total search procedures.
example {A B : FinRelStruct} (hA : TemplateWellFormed A) (hB : TemplateWellFormed B)
    (hs : A.1 = B.1) (hAB : HomExists A B) (S : List Bool → List (ℕ × ℕ))
    (hS : pcspSearchSolves A B S) (hp : IsPolyTime S) :
    IsPolyTime (pcspDecisionFromSearch B S) :=
  ((pcsp_specification.1 A B hA hB hs hAB).2 S hS).2 hp

-- A truncated input never passes validation.
example (B : FinRelStruct) (w : List (ℕ × ℕ)) : pcspValidate B ([true], w) = false := rfl

-- A missing key defaults to zero. Later entries for a key and keys outside the domain
-- are ignored, even when those entries are out of bounds.
example : pcspValidate (cliqueTemplate 2)
    (bitEncode (graphTemplate 2 [(0, 1)]), [(1, 1), (1, 9), (2, 9)]) = true := by
  simp only [pcspValidate, bitDecode_bitEncode, decide_eq_true_eq]
  unfold StructWellFormed SigWellFormed pcspWitness IsHom cliqueTemplate graphTemplate
  decide

-- An out-of-bounds image matters even on an isolated vertex.
example : pcspValidate (cliqueTemplate 2) (bitEncode (graphTemplate 1 []), [(0, 2)]) = false := by
  simp only [pcspValidate, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, _, h⟩
  exact absurd (h.1 0 Nat.zero_lt_one) (by decide)

-- A loop maps to a loop, but not to the target with no tuples: this is a gap instance.
example : ¬ pcspPromise (graphTemplate 1 []) (graphTemplate 1 [(0, 0)])
    (bitEncode (graphTemplate 1 [(0, 0)])) := by
  let A := graphTemplate 1 []
  let B := graphTemplate 1 [(0, 0)]
  have ha : TemplateWellFormed A := by
    unfold A graphTemplate TemplateWellFormed StructWellFormed SigWellFormed
    decide
  have hb : TemplateWellFormed B := by
    unfold B graphTemplate TemplateWellFormed StructWellFormed SigWellFormed
    decide
  have hab : HomExists A B := ⟨id, by unfold A B graphTemplate IsHom; decide⟩
  apply ((pcsp_specification.1 A B ha hb rfl hab).1 B hb rfl).2.1.mpr
  refine ⟨⟨id, by unfold B graphTemplate IsHom; decide⟩, ?_⟩
  rintro ⟨f, hf⟩
  exact List.not_mem_nil (hf.2.2 0 Nat.zero_lt_one [0, 0] (by decide))

-- The empty graph acquires one isolated vertex without changing the answer.
example : cspDec (cliqueTemplate 3) (bitEncode (graphTemplate 1 [])) =
    graphColoringDec (bitEncode ((0, [], 3) : GraphColoringInstance)) :=
  ((pcsp_specification.2.2 3 4 le_rfl (by decide)).2.2.2 (0, [], 3)
    (by unfold WellFormed; decide)).2.1

end CSLibExtTest.TheoryOfComputation.PromiseConstraintSatisfaction
