/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ClosestStringSatDecPolyManyOneRedClosestString
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reducibility to CLOSEST STRING

One reduction separates two formulas differing in a literal and rejects a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.ClosestStringSatDecPolyManyOneRedClosestString

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.ClosestString

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    closestStringDec (f (encodeCNF [[(1, true), (2, true)], [(1, false)], [(2, true)]])) =
      true ∧
    closestStringDec (f (encodeCNF [[(1, true), (2, true)], [(1, false)], [(2, false)]])) =
      false ∧
    closestStringDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_closestString
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => decide (i = 2), ?_⟩
    simp
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
    grind
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.ClosestStringSatDecPolyManyOneRedClosestString
