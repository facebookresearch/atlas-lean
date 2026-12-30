/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeChordalBipartiteDefs
import CSLibExt.Complexity.NPComplete.SteinerTreeChordalBipartiteMemNP
import CSLibExt.Complexity.NPComplete.SteinerTreeChordalBipartiteSatDecPolyManyOneRedSteinerTreeChordalBipartite
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# STEINER TREE IN CHORDAL BIPARTITE GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite

/-- **STEINER TREE IN CHORDAL BIPARTITE GRAPHS is NP-complete.** The decision problem, with the
terminals and the bound `K` on the number of vertices of the tree included in the input, belongs to
NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem steinerTreeChordalBipartite_npComplete :
    Cslib.Complexity.NPComplete steinerTreeChordalBipartiteDec :=
  Cslib.Complexity.NPComplete.mk steinerTreeChordalBipartite_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_steinerTreeChordalBipartite)

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite
