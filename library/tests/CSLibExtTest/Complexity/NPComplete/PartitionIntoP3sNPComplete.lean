/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoP3sNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of PARTITION INTO PATHS OF LENGTH 2 -/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoP3sNPComplete

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete partitionIntoP3sDec :=
  partitionIntoP3s_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete partitionIntoP3sDec :=
  partitionIntoP3s_npComplete

-- Membership in NP and NP-hardness.
example : partitionIntoP3sDec ∈ Cslib.Complexity.NP :=
  partitionIntoP3s_npComplete.1

example : Cslib.Complexity.NPHard partitionIntoP3sDec :=
  partitionIntoP3s_npComplete.2

-- SAT reduces to PARTITION INTO PATHS OF LENGTH 2 through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec partitionIntoP3sDec :=
  partitionIntoP3s_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.PartitionIntoP3sNPComplete
