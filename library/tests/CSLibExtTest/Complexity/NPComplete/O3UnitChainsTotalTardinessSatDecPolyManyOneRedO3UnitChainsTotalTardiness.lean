/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.O3UnitChainsTotalTardinessSatDecPolyManyOneRedO3UnitChainsTotalTardiness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to three-machine open shop with total tardiness

One polynomial-time map accepts a satisfiable formula, rejects it once a further unit clause
contradicts it, and rejects a truncated code.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace O3UnitChainsTotalTardinessSatDecPolyManyOneRedO3UnitChainsTotalTardiness

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.O3UnitChainsTotalTardiness

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    o3UnitChainsTotalTardinessDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    o3UnitChainsTotalTardinessDec
      (f (encodeCNF [[(0, true), (1, false)], [(1, true)], [(0, false)]])) = false ∧
    o3UnitChainsTotalTardinessDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_o3UnitChainsTotalTardiness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₀ : v 0 = false := by simpa using hv [(0, false)] (by simp)
    have h₁ : v 1 = true := by simpa using hv [(1, true)] (by simp)
    obtain ⟨x, ⟨rfl, hx⟩ | ⟨rfl, hx⟩⟩ : ∃ x, x = 0 ∧ v x = true ∨ x = 1 ∧ v x = false := by
      simpa using hv [(0, true), (1, false)] (by simp)
    · exact Bool.false_ne_true (h₀.symm.trans hx)
    · exact Bool.false_ne_true (hx.symm.trans h₁)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end O3UnitChainsTotalTardinessSatDecPolyManyOneRedO3UnitChainsTotalTardiness
end CSLibExtTest.Complexity.NPComplete
