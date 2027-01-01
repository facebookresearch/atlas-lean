/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.Numerical3DMNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of NUMERICAL 3-DIMENSIONAL MATCHING -/

namespace CSLibExtTest.Complexity.NPComplete.Numerical3DMNPComplete

open MetaMathlibExt.Complexity.NPComplete.Numerical3DM

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete numerical3DMDec :=
  numerical3DM_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete numerical3DMDec :=
  numerical3DM_npComplete

-- Membership in NP and NP-hardness.
example : numerical3DMDec ∈ Cslib.Complexity.NP :=
  numerical3DM_npComplete.1

example : Cslib.Complexity.NPHard numerical3DMDec :=
  numerical3DM_npComplete.2

-- SAT reduces to NUMERICAL 3-DIMENSIONAL MATCHING through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec numerical3DMDec :=
  numerical3DM_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.Numerical3DMNPComplete
