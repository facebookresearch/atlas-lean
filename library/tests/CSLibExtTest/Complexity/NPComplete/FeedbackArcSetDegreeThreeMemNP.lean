/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackArcSetDegreeThreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Tests for degree-three FEEDBACK ARC SET membership in NP

Extract the verifier on a directed triangle with a chord and on the same graph with one
additional incoming arc. Counting only incoming or only outgoing arcs would miss the violation.
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackArcSetDegreeThreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open FeedbackArcSetDegreeThree

-- In both fields, the missing high bit of a noncanonical code must be restored.
open MinimumEquivalentDigraph Cslib.Complexity.PolynomialEncoding.StreamScan in
example : scan arcStep arcFinish (false, false, none) (delimit [false] ++ [true, false]) =
    bitEncode ((2, 5) : ℕ × ℕ) := by decide

private def triangle : FeedbackArcSet.FeedbackArcSetInstance :=
  (3, [(0, 1), (1, 2), (2, 0), (0, 2)], 1)

private def overfull : FeedbackArcSet.FeedbackArcSetInstance :=
  (3, [(0, 1), (1, 2), (2, 0), (0, 2), (1, 0)], 2)

private theorem accepted : feedbackArcSetDegreeThreeDec (bitEncode triangle) = true := by
  simp only [feedbackArcSetDegreeThreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold triangle FeedbackArcSet.WellFormed; decide, fun v => ?_, by decide,
    by decide⟩, [0, 1, 2], List.Perm.refl _, by decide⟩
  by_cases h₀ : 0 = v
  · subst v; decide
  by_cases h₁ : 1 = v
  · subst v; decide
  by_cases h₂ : 2 = v
  · subst v; decide
  simp [triangle, h₀, h₁, h₂]

private theorem rejected : feedbackArcSetDegreeThreeDec (bitEncode overfull) = false := by
  have hw : ¬ WellFormed overfull := fun h => absurd (h.2.1 0) (by decide)
  simp [feedbackArcSetDegreeThreeDec, hw]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length ∧
      R (bitEncode triangle, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode overfull).length ∧
      R (bitEncode overfull, w) = true := by
  obtain ⟨p, R, hp, h⟩ := feedbackArcSetDegreeThree_mem_NP
  refine ⟨p, R, hp, (h _).mp accepted, fun hw => ?_⟩
  exact Bool.false_ne_true (rejected.symm.trans ((h _).mpr hw))

end CSLibExtTest.Complexity.NPComplete.FeedbackArcSetDegreeThreeMemNP
