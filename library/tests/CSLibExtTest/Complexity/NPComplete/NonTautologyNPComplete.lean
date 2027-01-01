/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NonTautologyNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of NON-TAUTOLOGY -/

namespace CSLibExtTest.Complexity.NPComplete.NonTautologyNPComplete

open MetaMathlibExt.Complexity.NPComplete.NonTautology

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete nonTautologyDec :=
  nonTautology_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete nonTautologyDec :=
  nonTautology_npComplete

-- Membership in NP and NP-hardness.
example : nonTautologyDec ∈ Cslib.Complexity.NP :=
  nonTautology_npComplete.1

example : Cslib.Complexity.NPHard nonTautologyDec :=
  nonTautology_npComplete.2

-- SAT reduces to NON-TAUTOLOGY through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec nonTautologyDec :=
  nonTautology_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.NonTautologyNPComplete
