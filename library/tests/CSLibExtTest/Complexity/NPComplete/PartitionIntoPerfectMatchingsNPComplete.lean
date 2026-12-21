/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of PARTITION INTO PERFECT MATCHINGS -/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoPerfectMatchingsNPComplete

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    partitionIntoPerfectMatchingsDec :=
  partitionIntoPerfectMatchings_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete partitionIntoPerfectMatchingsDec :=
  partitionIntoPerfectMatchings_npComplete

-- Membership in NP and NP-hardness.
example : partitionIntoPerfectMatchingsDec ∈ Cslib.Complexity.NP :=
  partitionIntoPerfectMatchings_npComplete.1

example : Cslib.Complexity.NPHard partitionIntoPerfectMatchingsDec :=
  partitionIntoPerfectMatchings_npComplete.2

-- SAT reduces to PARTITION INTO PERFECT MATCHINGS through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec partitionIntoPerfectMatchingsDec :=
  partitionIntoPerfectMatchings_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.PartitionIntoPerfectMatchingsNPComplete
