/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeHardness
import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to subcubic bipartite MINIMUM MAXIMAL MATCHING
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree

open BitstringEncoding Cslib.Complexity
open Cslib.Complexity.Karp (ColProper)
open MinimumMaximalMatching (MinimumMaximalMatchingFeasible)

-- With membership in NP, the reduction gives NP-completeness.
example : NPComplete minimumMaximalMatchingBipartiteDegreeThreeDec :=
  ⟨minimumMaximalMatchingBipartiteDegreeThree_mem_NP,
    .of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_minimumMaximalMatchingBipartiteDegreeThree⟩

-- For one edge there are two cycles of length six and six claws. The cycles close up.
example : (build 2 [(0, 1)]).1 = 36 ∧ (build 2 [(0, 1)]).2.1.length = 42 ∧
    (build 2 [(0, 1)]).2.2 = 10 := by decide
example : (5, 0) ∈ rawEdges 2 6 [(0, 1)] ∧ (11, 6) ∈ rawEdges 2 6 [(0, 1)] := by decide

-- One edge is 3-colorable, so its instance is accepted.
example : minimumMaximalMatchingBipartiteDegreeThreeDec (bitEncode (build 2 [(0, 1)])) = true := by
  simp only [minimumMaximalMatchingBipartiteDegreeThreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact (build_correct (by simp) (by decide)).2 ⟨fun v => if v = 0 then 0 else 1, by
    simp [ColProper]⟩

-- The complete graph on four vertices is not. Its instance is well-formed and still rejected.
example : WellFormed (build 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) ∧
    ¬ MinimumMaximalMatchingFeasible
      (build 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by
  have hw : WellFormed (build 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) :=
    wellFormed_build (u := fun q => ![0, 0, 0, 1, 1, 2] q.divNat)
      (w := fun q => ![1, 2, 3, 2, 3, 3] q.divNat) (by unfold Reserved; decide) (by decide)
  refine ⟨hw, fun h => ?_⟩
  obtain ⟨f, hf⟩ := (build_correct (by simp) (by decide)).1 ⟨hw, h⟩
  simp only [ColProper, List.forall_mem_cons] at hf
  omega

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree
