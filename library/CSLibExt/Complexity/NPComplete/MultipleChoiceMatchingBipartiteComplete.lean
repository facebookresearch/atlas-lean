/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartiteDefs
import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartiteHardness
import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartiteMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # MULTIPLE CHOICE MATCHING (bipartite, classes of at most 2 edges, `2K = |V|`) is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartite

/-- **MULTIPLE CHOICE MATCHING (bipartite, classes of at most 2 edges, `2K = |V|`) is
NP-complete.** The decision problem over bitstrings belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [GT55], comment, which states this restriction for a partition
of the edges into classes; Itai, Rodeh and Tanimoto (1978), Section 2, whose related formulation
lets one edge occur in several conflict pairs rather than in one class; Itai and Rodeh (1977). -/
public theorem multipleChoiceMatchingBipartite_npComplete :
    Cslib.Complexity.NPComplete multipleChoiceMatchingBipartiteDec :=
  Cslib.Complexity.NPComplete.mk multipleChoiceMatchingBipartite_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multipleChoiceMatchingBipartite)

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartite
