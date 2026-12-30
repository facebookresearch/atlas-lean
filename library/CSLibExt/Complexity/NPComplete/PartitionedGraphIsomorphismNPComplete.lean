/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionedGraphIsomorphismDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartitionedGraphIsomorphismHardness
import CSLibExt.Complexity.NPComplete.PartitionedGraphIsomorphismMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PARTITIONED GRAPH ISOMORPHISM is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism

/-- **PARTITIONED GRAPH ISOMORPHISM is NP-complete.** The decision problem PARTITIONED GRAPH
ISOMORPHISM belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide" (fourth edition), Journal of
Algorithms 3 (1982), 288-300, doi:10.1016/0196-6774(82)90026-8, problem [2] PARTITIONED GRAPH
ISOMORPHISM (reference: F. Yao; transformation from EXACT COVER BY 3-SETS); F. F. Yao, "Graph
2-isomorphism is NP-complete", Information Processing Letters 9 (1979), 68-72,
doi:10.1016/0020-0190(79)90130-3. -/
public theorem partitionedGraphIsomorphism_npComplete :
    Cslib.Complexity.NPComplete partitionedGraphIsomorphismDec :=
  Cslib.Complexity.NPComplete.mk partitionedGraphIsomorphism_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_partitionedGraphIsomorphism)

end MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism
