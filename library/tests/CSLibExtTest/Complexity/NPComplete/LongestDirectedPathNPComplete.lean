/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LongestDirectedPathNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of LONGEST DIRECTED PATH -/

namespace CSLibExtTest.Complexity.NPComplete.LongestDirectedPathNPComplete

open MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete longestDirectedPathDec :=
  longestDirectedPath_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete longestDirectedPathDec :=
  longestDirectedPath_npComplete

-- Membership in NP and NP-hardness.
example : longestDirectedPathDec ∈ Cslib.Complexity.NP :=
  longestDirectedPath_npComplete.1

example : Cslib.Complexity.NPHard longestDirectedPathDec :=
  longestDirectedPath_npComplete.2

-- SAT reduces to LONGEST DIRECTED PATH through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec longestDirectedPathDec :=
  longestDirectedPath_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.LongestDirectedPathNPComplete
