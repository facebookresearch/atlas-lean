/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TotalTardinessNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of TOTAL TARDINESS -/

namespace CSLibExtTest.Complexity.NPComplete.TotalTardinessNPComplete

open MetaMathlibExt.Complexity.NPComplete.TotalTardiness

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete totalTardinessDec :=
  totalTardiness_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete totalTardinessDec :=
  totalTardiness_npComplete

-- Membership in NP and NP-hardness.
example : totalTardinessDec ∈ Cslib.Complexity.NP :=
  totalTardiness_npComplete.1

example : Cslib.Complexity.NPHard totalTardinessDec :=
  totalTardiness_npComplete.2

-- SAT reduces to TOTAL TARDINESS through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec totalTardinessDec :=
  totalTardiness_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.TotalTardinessNPComplete
