/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4FreeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4FreeEdgePartitionIntoTrianglesK4FreeMemNP
import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4FreeHardness

/-!
# EDGE PARTITION INTO TRIANGLES FOR K4-FREE GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free

/-- **EDGE PARTITION INTO TRIANGLES FOR K4-FREE GRAPHS is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 3
(1982), 182-195, doi:10.1016/0196-6774(82)90018-9 (problem [1] EDGE-PARTITION INTO TRIANGLES and
its comment). I. Holyer, "The NP-completeness of some edge-partition problems", SIAM Journal on
Computing 10 (1981), 713-717, doi:10.1137/0210054. C. J. Colbourn, "The complexity of completing
partial Latin squares", Discrete Applied Mathematics 8 (1984), 25-30,
doi:10.1016/0166-218X(84)90075-1. -/
public theorem edgePartitionIntoTrianglesK4Free_npComplete :
    Cslib.Complexity.NPComplete edgePartitionIntoTrianglesK4FreeDec :=
  Cslib.Complexity.NPComplete.mk edgePartitionIntoTrianglesK4Free_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_edgePartitionIntoTrianglesK4Free)

end MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free
