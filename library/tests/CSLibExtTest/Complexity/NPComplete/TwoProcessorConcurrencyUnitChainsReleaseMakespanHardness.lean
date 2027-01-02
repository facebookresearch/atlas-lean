/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespanHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the hardness of `P2|chains; rᵢ; pᵢ = 1; sizeᵢ|C_max`

The scheduling problem is NP-hard. A formula in conjunctive normal form is satisfiable exactly when
its image decodes to a well-formed instance that has a schedule.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespanHardness

open Cslib.CookLevin
open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespan

example : Cslib.Complexity.NPHard twoProcessorConcurrencyUnitChainsReleaseMakespanDec :=
  .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_twoProcessorConcurrencyUnitChainsReleaseMakespan

example : ∃ F : List Bool → List Bool, Cslib.Complexity.IsPolyTime F ∧ ∀ φ : CNF,
    CNFSat φ ↔ ∃ i : TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance,
      bitDecode (F (encodeCNF φ)) = some i ∧ WellFormed i ∧
        TwoProcessorConcurrencyUnitChainsReleaseMakespanFeasible i := by
  obtain ⟨F, hF, h⟩ := satDec_polyManyOneRed_twoProcessorConcurrencyUnitChainsReleaseMakespan
  refine ⟨F, hF, fun φ => ?_⟩
  rw [← Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF, h,
    twoProcessorConcurrencyUnitChainsReleaseMakespanDec]
  cases bitDecode (α := TwoProcessorConcurrencyUnitChainsReleaseMakespanInstance)
    (F (encodeCNF φ)) <;> simp

end CSLibExtTest.Complexity.NPComplete.TwoProcessorConcurrencyUnitChainsReleaseMakespanHardness
