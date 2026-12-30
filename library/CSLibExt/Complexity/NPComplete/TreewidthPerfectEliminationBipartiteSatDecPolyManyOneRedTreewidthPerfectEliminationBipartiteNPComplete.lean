/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartiteSatDecPolyManyOneRedTreewidthPerfectEliminationBipartite
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartiteMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TREEWIDTH ON PERFECT ELIMINATION BIPARTITE GRAPHS is NP-complete

## References

- T. Liu, "Restricted bipartite graphs: comparison and hardness results", in Algorithmic Aspects
  in Information and Management (AAIM 2014), Lecture Notes in Computer Science 8546, Springer
  (2014), 241-252, doi:10.1007/978-3-319-07956-1_22 (abstract).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartite

/-- **TREEWIDTH ON PERFECT ELIMINATION BIPARTITE GRAPHS is NP-complete.** The decision problem
belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one
reduction. -/
public theorem treewidthPerfectEliminationBipartite_npComplete :
    Cslib.Complexity.NPComplete treewidthPerfectEliminationBipartiteDec :=
  Cslib.Complexity.NPComplete.mk treewidthPerfectEliminationBipartite_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_treewidthPerfectEliminationBipartite)

end MetaMathlibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartite
