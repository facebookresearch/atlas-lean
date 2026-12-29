/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HospitalsResidentsWithCouplesHardness
import CSLibExt.Complexity.NPComplete.HospitalsResidentsWithCouplesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

open MetaMathlibExt.Complexity.NPComplete.HospitalsResidentsWithCouples
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The same reduction works for every CNF and rejects every malformed input.
example : ∃ F : List Bool → List Bool, Cslib.Complexity.IsPolyTime F ∧
    (∀ φ, hospitalsResidentsWithCouplesDec (F (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    ∀ w, decodeCNF w = none → hospitalsResidentsWithCouplesDec (F w) = false := by
  obtain ⟨F, hF, correct⟩ := satDec_polyManyOneRed_hospitalsResidentsWithCouples
  refine ⟨F, hF, fun φ => ?_, fun w hw => ?_⟩
  · rw [← correct, satDec_encodeCNF]
  · exact (correct w).symm.trans (satDec_of_decodeCNF_eq_none hw)

example : Cslib.Complexity.NPComplete hospitalsResidentsWithCouplesDec :=
  Cslib.Complexity.NPComplete.mk hospitalsResidentsWithCouples_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_hospitalsResidentsWithCouples)
