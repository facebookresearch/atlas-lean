/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RuralPostmanNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of RURAL POSTMAN -/

namespace CSLibExtTest.Complexity.NPComplete.RuralPostmanNPComplete

open MetaMathlibExt.Complexity.NPComplete.RuralPostman

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete ruralPostmanDec :=
  ruralPostman_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete ruralPostmanDec :=
  ruralPostman_npComplete

-- Membership in NP and NP-hardness.
example : ruralPostmanDec ∈ Cslib.Complexity.NP :=
  ruralPostman_npComplete.1

example : Cslib.Complexity.NPHard ruralPostmanDec :=
  ruralPostman_npComplete.2

-- SAT reduces to RURAL POSTMAN through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec ruralPostmanDec :=
  ruralPostman_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.RuralPostmanNPComplete
