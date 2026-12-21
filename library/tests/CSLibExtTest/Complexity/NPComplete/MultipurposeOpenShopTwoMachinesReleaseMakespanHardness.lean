/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespanHardness
import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The reduction and the independent verifier apply to the same decision language.
example : Cslib.Complexity.NPComplete multipurposeOpenShopTwoMachinesReleaseMakespanDec :=
  Cslib.Complexity.NPComplete.mk multipurposeOpenShopTwoMachinesReleaseMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_multipurposeOpenShopTwoMachinesReleaseMakespan)

-- One map handles both encoded formulas and inputs that fail to decode.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    (∀ φ, multipurposeOpenShopTwoMachinesReleaseMakespanDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    ∀ x, decodeCNF x = none → multipurposeOpenShopTwoMachinesReleaseMakespanDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeOpenShopTwoMachinesReleaseMakespan
  refine ⟨f, hf, fun φ => ?_, fun x hx => ?_⟩
  · rw [← h, satDec_encodeCNF]
  · exact (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan
