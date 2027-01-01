/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FixedPointFreeAutomorphismSatDecPolyManyOneRedFixedPointFreeAutomorphism
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete
namespace FixedPointFreeAutomorphismSatDecPolyManyOneRedFixedPointFreeAutomorphism

open MetaMathlibExt.Complexity.NPComplete.FixedPointFreeAutomorphism
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

-- One reduction handles a satisfiable formula with both polarities, contradictory units,
-- and a malformed SAT input.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    fixedPointFreeAutomorphismDec (f (encodeCNF [[(0, true)], [(0, false), (1, true)]])) = true ∧
    fixedPointFreeAutomorphismDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    fixedPointFreeAutomorphismDec (f []) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_fixedPointFreeAutomorphism
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hs
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    have ht := hv [(2, true)] (by simp)
    have hf := hv [(2, false)] (by simp)
    simp at ht hf
    simp_all
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end FixedPointFreeAutomorphismSatDecPolyManyOneRedFixedPointFreeAutomorphism
end CSLibExtTest.Complexity.NPComplete
