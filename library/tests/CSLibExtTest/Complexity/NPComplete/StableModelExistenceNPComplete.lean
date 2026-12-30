/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.StableModelExistenceNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of STABLE MODEL EXISTENCE -/

namespace CSLibExtTest.Complexity.NPComplete.StableModelExistenceNPComplete

open MetaMathlibExt.Complexity.NPComplete.StableModelExistence

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete stableModelExistenceDec :=
  stableModelExistence_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete stableModelExistenceDec :=
  stableModelExistence_npComplete

-- Membership in NP and NP-hardness.
example : stableModelExistenceDec ∈ Cslib.Complexity.NP :=
  stableModelExistence_npComplete.1

example : Cslib.Complexity.NPHard stableModelExistenceDec :=
  stableModelExistence_npComplete.2

-- SAT reduces to STABLE MODEL EXISTENCE through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec stableModelExistenceDec :=
  stableModelExistence_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.StableModelExistenceNPComplete
