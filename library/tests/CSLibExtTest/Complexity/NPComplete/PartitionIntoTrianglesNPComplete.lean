/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of PARTITION INTO TRIANGLES -/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoTrianglesNPComplete

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete partitionIntoTrianglesDec :=
  partitionIntoTriangles_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete partitionIntoTrianglesDec :=
  partitionIntoTriangles_npComplete

-- Membership in NP and NP-hardness.
example : partitionIntoTrianglesDec ∈ Cslib.Complexity.NP :=
  partitionIntoTriangles_npComplete.1

example : Cslib.Complexity.NPHard partitionIntoTrianglesDec :=
  partitionIntoTriangles_npComplete.2

-- SAT reduces to PARTITION INTO TRIANGLES through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec partitionIntoTrianglesDec :=
  partitionIntoTriangles_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.PartitionIntoTrianglesNPComplete
