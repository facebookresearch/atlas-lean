/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagationNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of SIDE-EFFECT-FREE DELETION PROPAGATION -/

namespace CSLibExtTest.Complexity.NPComplete.SideEffectFreeDeletionPropagationNPComplete

open MetaMathlibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagation

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    sideEffectFreeDeletionPropagationDec :=
  sideEffectFreeDeletionPropagation_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete sideEffectFreeDeletionPropagationDec :=
  sideEffectFreeDeletionPropagation_npComplete

-- Membership in NP and NP-hardness.
example : sideEffectFreeDeletionPropagationDec ∈ Cslib.Complexity.NP :=
  sideEffectFreeDeletionPropagation_npComplete.1

example : Cslib.Complexity.NPHard sideEffectFreeDeletionPropagationDec :=
  sideEffectFreeDeletionPropagation_npComplete.2

-- SAT reduces to SIDE-EFFECT-FREE DELETION PROPAGATION through NP-hardness.
example :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec sideEffectFreeDeletionPropagationDec :=
  sideEffectFreeDeletionPropagation_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.SideEffectFreeDeletionPropagationNPComplete
