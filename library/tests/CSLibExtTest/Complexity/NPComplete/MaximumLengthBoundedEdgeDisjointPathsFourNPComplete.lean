/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFourNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS with `K = 4` -/

namespace CSLibExtTest.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFourNPComplete

open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK
open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFour

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete (fixedBoundDec 4) :=
  maximumLengthBoundedEdgeDisjointPathsFour_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete (fixedBoundDec 4) :=
  maximumLengthBoundedEdgeDisjointPathsFour_npComplete

-- Membership in NP and NP-hardness.
example : fixedBoundDec 4 ∈ Cslib.Complexity.NP :=
  maximumLengthBoundedEdgeDisjointPathsFour_npComplete.1

example : Cslib.Complexity.NPHard (fixedBoundDec 4) :=
  maximumLengthBoundedEdgeDisjointPathsFour_npComplete.2

-- SAT reduces to the problem through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (fixedBoundDec 4) :=
  maximumLengthBoundedEdgeDisjointPathsFour_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFourNPComplete
