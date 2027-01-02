/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMOpenShopThreeMachinesHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopThreeMachines

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Hardness transfers without an assumption about membership in NP.
example : Cslib.Complexity.NPHard mpmOpenShopThreeMachinesDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_mpmOpenShopThreeMachines

-- One map works for all formulas and rejects every undecodable SAT input.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    (∀ φ : CNF, mpmOpenShopThreeMachinesDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    (∀ x, decodeCNF x = none → mpmOpenShopThreeMachinesDec (f x) = false) := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_mpmOpenShopThreeMachines
  refine ⟨f, hf, fun φ => ?_, fun x hx => ?_⟩
  · rw [← h, satDec_encodeCNF]
  · rw [← h, satDec_of_decodeCNF_eq_none hx]

-- Both machines can be full even with an empty interval inside a busy one on machine 0.
example : MPMOpenShopThreeMachinesFeasible ((1, [[2], [2], [0]], 2), [[0, 1]]) :=
  ⟨![![0], ![0], ![1]], ![![0], ![1], ![0]],
    by unfold MultipurposeOpenShopPrecedenceMakespan.IsMPMOpenShopSchedule; decide,
    by unfold MultipurposeFlowShopPrecedenceMakespan.completionTime; decide⟩

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopThreeMachines
