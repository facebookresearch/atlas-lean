/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarThreeIndexAssignmentNPComplete
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic

/-! # Tests for PLANAR 3-INDEX ASSIGNMENT -/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarThreeIndexAssignment

open BitstringEncoding ComplexityTheory

/-- Both parts apply to the same bitstring language, without a promise on the input. -/
example : planarThreeIndexAssignmentDec ∈ NP ∧
    ∀ L : DecisionProblem, L ∈ NP →
      Cslib.CookLevin.PolyManyOneRed L planarThreeIndexAssignmentDec :=
  planarThreeIndexAssignment_npComplete

/-- The square `[[0, 1], [1, 0]]` selects costs `-5, 1, 2, -1`, reaching a negative budget. -/
example : planarThreeIndexAssignmentDec (bitEncode ((2,
    [(0, 5), (9, 0), (9, 0), (1, 0), (9, 0), (2, 0), (1, 2), (9, 0)], 0, 3) :
      PlanarThreeIndexAssignmentInstance)) = true := by
  simp only [planarThreeIndexAssignmentDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, (fun a b : Fin 2 => a + b),
    fun _ _ _ => add_left_cancel, fun _ _ _ => add_right_cancel, ?_⟩
  simp only [Fin.sum_univ_two]
  decide

end MetaMathlibExt.Complexity.NPComplete.PlanarThreeIndexAssignment
