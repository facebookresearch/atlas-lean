/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the hardness of `P2|chains;p_i=1;size_i|L_max`

The reduction from SAT makes the scheduling problem NP-hard, and NP-complete together with its
membership in NP. It sends satisfiable formulas, and only those, to yes-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessHardness

open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness

-- Every language in NP reduces to the scheduling problem, which itself lies in NP.
private theorem npHard : NPHard twoProcessorUnitSizeChainsMaxLatenessDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_twoProcessorUnitSizeChainsMaxLateness

example : NPComplete twoProcessorUnitSizeChainsMaxLatenessDec :=
  NPComplete.mk twoProcessorUnitSizeChainsMaxLateness_mem_NP npHard

-- The instance of a formula is a yes-instance exactly when the formula is satisfiable.
example : ∃ F : List Bool → List Bool, IsPolyTime F ∧ ∀ φ : Cslib.CookLevin.CNF,
    twoProcessorUnitSizeChainsMaxLatenessDec (F (Cslib.CookLevin.encodeCNF φ)) = true ↔
      Cslib.CookLevin.CNFSat φ := by
  obtain ⟨F, hF, h⟩ := satDec_polyManyOneRed_twoProcessorUnitSizeChainsMaxLateness
  exact ⟨F, hF, fun φ => by rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]⟩

end CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessHardness
