/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DensestKSubgraphChordalDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DensestKSubgraphChordalHardness
import CSLibExt.Complexity.NPComplete.DensestKSubgraphChordalMemNP

/-!
# K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DensestKSubgraphChordal

/-- **K-CLUSTER (DENSEST k-SUBGRAPH) on chordal graphs is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: D. G. Corneil and Y. Perl, "Clustering and domination in perfect graphs", Discrete
Applied Mathematics 9(1) (1984), 27-39, doi:10.1016/0166-218X(84)90088-X (abstract). -/
public theorem densestKSubgraphChordal_npComplete :
    Cslib.Complexity.NPComplete densestKSubgraphChordalDec :=
  Cslib.Complexity.NPComplete.mk densestKSubgraphChordal_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_densestKSubgraphChordal)

end MetaMathlibExt.Complexity.NPComplete.DensestKSubgraphChordal
