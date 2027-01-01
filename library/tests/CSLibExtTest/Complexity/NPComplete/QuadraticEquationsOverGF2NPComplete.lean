/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.QuadraticEquationsOverGF2NPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of QUADRATIC EQUATIONS OVER GF[2] -/

namespace CSLibExtTest.Complexity.NPComplete.QuadraticEquationsOverGF2NPComplete

open MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete quadraticEquationsOverGF2Dec :=
  quadraticEquationsOverGF2_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete quadraticEquationsOverGF2Dec :=
  quadraticEquationsOverGF2_npComplete

-- Membership in NP and NP-hardness.
example : quadraticEquationsOverGF2Dec ∈ Cslib.Complexity.NP :=
  quadraticEquationsOverGF2_npComplete.1

example : Cslib.Complexity.NPHard quadraticEquationsOverGF2Dec :=
  quadraticEquationsOverGF2_npComplete.2

-- SAT reduces to QUADRATIC EQUATIONS OVER GF[2] through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec quadraticEquationsOverGF2Dec :=
  quadraticEquationsOverGF2_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.QuadraticEquationsOverGF2NPComplete
