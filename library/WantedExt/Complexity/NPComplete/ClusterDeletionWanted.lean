/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CLUSTER DELETION is NP-complete

Source:
R. Shamir, R. Sharan and D. Tsur, "Cluster graph modification problems", Discrete Applied
Mathematics 144(1-2) (2004), 173-182, doi:10.1016/j.dam.2004.01.007 (Theorem 12; NP-completeness
first shown by A. Natanzon, *Complexity and approximation of some graph modification problems*,
Master's thesis, Tel Aviv University, 1999).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ClusterDeletionDefs
public import CSLibExt.Complexity.NPComplete.ClusterDeletionMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClusterDeletion

/-!
# CLUSTER DELETION is NP-complete

`ClusterDeletionDefs` defines the decision problem and `ClusterDeletionMemNP` proves membership
in NP. The remaining half of NP-completeness is the reduction from SAT.
-/

/-- **SAT reduces to CLUSTER DELETION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Shamir, Sharan and Tsur (2004), Theorem 12; Natanzon
(1999). -/
public theorem_wanted satDec_polyManyOneRed_clusterDeletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec clusterDeletionDec

end MetaMathlibExt.Complexity.NPComplete.ClusterDeletion
