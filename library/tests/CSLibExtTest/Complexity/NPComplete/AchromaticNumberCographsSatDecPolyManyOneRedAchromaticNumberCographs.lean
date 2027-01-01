/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseToBinary
import
CSLibExt.Complexity.NPComplete.AchromaticNumberCographsSatDecPolyManyOneRedAchromaticNumberCographs

/-!
# Testing the reduction to achromatic number on cographs

One polynomial-time map separates a satisfiable formula from contradictory unit clauses
and rejects a string with an unterminated length prefix.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace AchromaticNumberCographsSatDecPolyManyOneRedAchromaticNumberCographs

open MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCographs

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    achromaticNumberCographsDec (f (encodeCNF [[(2, true), (3, false)], [(2, false)]])) = true ∧
    achromaticNumberCographsDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    achromaticNumberCographsDec (f [true, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_achromaticNumberCographs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => false, ?_⟩
    simp
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by rfl)

end AchromaticNumberCographsSatDecPolyManyOneRedAchromaticNumberCographs
end CSLibExtTest.Complexity.NPComplete
