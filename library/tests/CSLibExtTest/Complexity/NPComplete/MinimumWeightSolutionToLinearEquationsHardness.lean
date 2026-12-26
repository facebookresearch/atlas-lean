/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquationsHardness
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect

/-! # Boundary cases for the sparse linear system reduction -/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations

open Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    minimumWeightSolutionToLinearEquationsDec :=
  satDec_polyManyOneRed_minimumWeightSolutionToLinearEquations

-- Even the empty list gives a positive bound and permits the empty selection.
example : minimumWeightSolutionToLinearEquationsDec (transform (encodeSS [] 0)) = true := by
  rw [← correct, subsetSumDec_encodeSS_eq_true]
  exact ⟨[], .slnil, rfl⟩

-- The fallback used for malformed VERTEX COVER instances remains a no-instance.
example : minimumWeightSolutionToLinearEquationsDec (transform noSS) = false := by
  rw [noSS, ← correct]
  exact subsetSumDec_noSS

-- Repeated summands are independent choices.
example : minimumWeightSolutionToLinearEquationsDec (transform (encodeSS [3, 3] 6)) = true := by
  rw [← correct, subsetSumDec_encodeSS_eq_true]
  exact ⟨[3, 3], .refl _, rfl⟩

-- A fractional choice of one half would satisfy the weighted equation but not the budget.
example : minimumWeightSolutionToLinearEquationsDec (transform (encodeSS [2] 1)) = false := by
  rw [← correct, Bool.eq_false_iff, ne_eq, subsetSumDec_encodeSS_eq_true]
  rintro ⟨s, hs, h⟩
  rcases List.sublist_cons_iff.mp hs with hnil | ⟨s', rfl, hnil⟩
  · simp [List.sublist_nil.mp hnil] at h
  · simp [List.sublist_nil.mp hnil] at h

end MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
