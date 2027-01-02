/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RegisterSufficiencyForLoopsNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of REGISTER SUFFICIENCY FOR LOOPS -/

namespace CSLibExtTest.Complexity.NPComplete.RegisterSufficiencyForLoopsNPComplete

open MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyForLoops

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    registerSufficiencyForLoopsDec :=
  registerSufficiencyForLoops_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete registerSufficiencyForLoopsDec :=
  registerSufficiencyForLoops_npComplete

-- Membership in NP and NP-hardness.
example : registerSufficiencyForLoopsDec ∈ Cslib.Complexity.NP :=
  registerSufficiencyForLoops_npComplete.1

example : Cslib.Complexity.NPHard registerSufficiencyForLoopsDec :=
  registerSufficiencyForLoops_npComplete.2

-- SAT reduces to REGISTER SUFFICIENCY FOR LOOPS through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    registerSufficiencyForLoopsDec :=
  registerSufficiencyForLoops_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.RegisterSufficiencyForLoopsNPComplete
