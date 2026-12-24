/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceTotalCompletionTimeSatDecPolyManyOneRedMultipurposeOpenShopPrecedenceTotalCompletionTime
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceTotalCompletionTime

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

-- One polynomial-time map handles the empty conjunction, an empty clause and a malformed code.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    multipurposeOpenShopPrecedenceTotalCompletionTimeDec (f (encodeCNF [])) = true ∧
    multipurposeOpenShopPrecedenceTotalCompletionTimeDec (f (encodeCNF [[]])) = false ∧
    multipurposeOpenShopPrecedenceTotalCompletionTimeDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_multipurposeOpenShopPrecedenceTotalCompletionTime
  refine ⟨f, hf, ?_⟩
  rw [← he, ← he, ← he]
  refine ⟨(satDec_encodeCNF []).mpr ⟨fun _ => false, by simp⟩, ?_,
    satDec_of_decodeCNF_eq_none rfl⟩
  rw [← Bool.not_eq_true, satDec_encodeCNF]
  rintro ⟨v, hv⟩
  obtain ⟨x, b, h, _⟩ := hv [] (by simp)
  exact List.not_mem_nil h

-- Hardness follows without assuming membership in NP.
example : Cslib.Complexity.NPHard multipurposeOpenShopPrecedenceTotalCompletionTimeDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_multipurposeOpenShopPrecedenceTotalCompletionTime

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceTotalCompletionTime
