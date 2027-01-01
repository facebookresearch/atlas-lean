/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ShisenShoNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of GENERALIZED SHISEN-SHO -/

namespace CSLibExtTest.Complexity.NPComplete.ShisenShoNPComplete

open MetaMathlibExt.Complexity.NPComplete.ShisenSho

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete shisenShoDec :=
  shisenSho_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete shisenShoDec :=
  shisenSho_npComplete

-- Membership in NP and NP-hardness.
example : shisenShoDec ∈ Cslib.Complexity.NP :=
  shisenSho_npComplete.1

example : Cslib.Complexity.NPHard shisenShoDec :=
  shisenSho_npComplete.2

-- SAT reduces to GENERALIZED SHISEN-SHO through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec shisenShoDec :=
  shisenSho_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.ShisenShoNPComplete
