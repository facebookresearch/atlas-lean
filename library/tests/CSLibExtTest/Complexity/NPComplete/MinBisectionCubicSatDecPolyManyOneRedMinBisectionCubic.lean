/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinBisectionCubicSatDecPolyManyOneRedMinBisectionCubic
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT instances under the reduction to cubic minimum bisection

One polynomial-time map separates two consistent unit clauses from conflicting unit clauses
and rejects a truncated formula encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinBisectionCubicSatDecPolyManyOneRedMinBisectionCubic

open MetaMathlibExt.Complexity.NPComplete.MinBisectionCubic
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    minBisectionCubicDec (f (encodeCNF [[(1, true)], [(2, false)]])) = true ∧
    minBisectionCubicDec (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    minBisectionCubicDec (f [true, false]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minBisectionCubic
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun i => decide (i = 1), by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ht := hv [(1, true)] (by simp)
    have hf' := hv [(1, false)] (by simp)
    simp at ht hf'
    exact Bool.false_ne_true (hf'.symm.trans ht)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.MinBisectionCubicSatDecPolyManyOneRedMinBisectionCubic
