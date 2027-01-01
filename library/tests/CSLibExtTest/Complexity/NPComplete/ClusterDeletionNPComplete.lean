/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ClusterDeletionNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of CLUSTER DELETION -/

namespace CSLibExtTest.Complexity.NPComplete.ClusterDeletionNPComplete

open MetaMathlibExt.Complexity.NPComplete.ClusterDeletion

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete clusterDeletionDec :=
  clusterDeletion_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete clusterDeletionDec :=
  clusterDeletion_npComplete

-- Membership in NP and NP-hardness.
example : clusterDeletionDec ∈ Cslib.Complexity.NP :=
  clusterDeletion_npComplete.1

example : Cslib.Complexity.NPHard clusterDeletionDec :=
  clusterDeletion_npComplete.2

-- SAT reduces to CLUSTER DELETION through NP-hardness.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec clusterDeletionDec :=
  clusterDeletion_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.ClusterDeletionNPComplete
