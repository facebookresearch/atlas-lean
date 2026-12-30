/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of 3-DIMENSIONAL ASSIGNMENT -/

namespace CSLibExtTest.Complexity.NPComplete.ThreeDimensionalAssignmentNPComplete

open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment

example :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete threeDimensionalAssignmentDec :=
  threeDimensionalAssignment_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete threeDimensionalAssignmentDec :=
  threeDimensionalAssignment_npComplete

-- Membership in NP and NP-hardness.
example : threeDimensionalAssignmentDec ∈ Cslib.Complexity.NP :=
  threeDimensionalAssignment_npComplete.1

example : Cslib.Complexity.NPHard threeDimensionalAssignmentDec :=
  threeDimensionalAssignment_npComplete.2

-- SAT reduces to 3-DIMENSIONAL ASSIGNMENT through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec threeDimensionalAssignmentDec :=
  threeDimensionalAssignment_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.ThreeDimensionalAssignmentNPComplete
