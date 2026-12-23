/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrackHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrack

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

/-- The public reduction theorem has the required type. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec cliqueUnitThreeCircularTrackDec :=
  satDec_polyManyOneRed_cliqueUnitThreeCircularTrack

-- The map accepts the empty conjunction and rejects both the single empty clause and a truncated
-- input. The empty conjunction gives Karp's instance with no vertices and target `0`, which the
-- reduction pads with one isolated vertex.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    cliqueUnitThreeCircularTrackDec (f (encodeCNF [])) = true ∧
    cliqueUnitThreeCircularTrackDec (f (encodeCNF [[]])) = false ∧
    cliqueUnitThreeCircularTrackDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_cliqueUnitThreeCircularTrack
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrack
