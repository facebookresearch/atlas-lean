/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFreeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFreeHardness
import CSLibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFreeMemNP

/-!
# GRAPH COLORING ON (2K2, net)-FREE GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFree

/-- **GRAPH COLORING ON (2K2, net)-FREE GRAPHS is NP-complete.** The graph has no induced `2K₂`
or net, and the input color bound `K` satisfies `1 ≤ K ≤ n` for `n` vertices. The decision
problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC NUMBER),
the problem restricted here. D. Schindl, "Some new hereditary classes where graph coloring
remains NP-hard", Discrete Mathematics 295 (2005), 197-202, doi:10.1016/j.disc.2005.03.003. P.
A. Golovach, M. Johnson, D. Paulusma, and J. Song, "A survey on the computational complexity of
coloring graphs with forbidden subgraphs", Journal of Graph Theory 84 (2017), 331-363,
doi:10.1002/jgt.22028, arXiv:1407.1482, Theorem 17 (Schindl's theorem). -/
public theorem graphColoringTwoKTwoNetFree_npComplete :
    Cslib.Complexity.NPComplete graphColoringTwoKTwoNetFreeDec :=
  Cslib.Complexity.NPComplete.mk graphColoringTwoKTwoNetFree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_graphColoringTwoKTwoNetFree)

end MetaMathlibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFree
