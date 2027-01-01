/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphSquareRootDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.GraphSquareRootHardness
import CSLibExt.Complexity.NPComplete.GraphSquareRootMemNP

/-!
# GRAPH SQUARE ROOT is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot

/-- **GRAPH SQUARE ROOT is NP-complete:** the decision problem on bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: R. Motwani and M. Sudan, "Computing roots of graphs is hard", Discrete Applied
Mathematics 54 (1994), 81-88, doi:10.1016/0166-218X(94)00023-9. B. Farzad and M. Karimi,
"Square-root finding problem in graphs, a complete dichotomy theorem", arXiv:1210.7684 (2012),
Section 1. -/
public theorem graphSquareRoot_npComplete :
    Cslib.Complexity.NPComplete graphSquareRootDec :=
  Cslib.Complexity.NPComplete.mk graphSquareRoot_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_graphSquareRoot)

end MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot
