/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.ClusterDeletionDefs
import CSLibExt.Complexity.NPComplete.ClusterDeletionHardness
import CSLibExt.Complexity.NPComplete.ClusterDeletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# CLUSTER DELETION is NP-complete

This module proves `clusterDeletion_npComplete`: CLUSTER DELETION is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ClusterDeletion

/-- **CLUSTER DELETION is NP-complete.** The decision problem CLUSTER DELETION belongs to NP, and
every decision problem $L$ in NP has a polynomial-time many-one reduction to it.

It follows from `MetaMathlibExt.Complexity.NPComplete.ClusterDeletion.clusterDeletion_mem_NP`
and `MetaMathlibExt.Complexity.NPComplete.ClusterDeletion.satDec_polyManyOneRed_clusterDeletion`:
`Cslib.Complexity.NPHard.of_polyManyOneRed` carries the NP-hardness of SAT from
`Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete` along the reduction.

Source: derived here from the repository page `cluster-deletion-np-complete.md` in
`graph/roadmap/TheoryOfComputation/np-completeness/graph-covering-and-domination/`
(subfolder `cluster-deletion/`), which credits
[R. Shamir, R. Sharan and D. Tsur, *Cluster graph modification problems*
(Theorem 12)][shamir2004cluster] (not read; unverified) and A. Natanzon, *Complexity and
approximation of some graph modification problems*, Master's thesis, Tel Aviv University (1999)
(not read; unverified). -/
public theorem clusterDeletion_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete clusterDeletionDec :=
  ⟨clusterDeletion_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_clusterDeletion⟩

end MetaMathlibExt.Complexity.NPComplete.ClusterDeletion
