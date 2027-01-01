/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityC4C5FreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeColorabilityC4C5FreeHardness
import CSLibExt.Complexity.NPComplete.ThreeColorabilityC4C5Free
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 3-COLORABILITY OF (C4, C5)-FREE GRAPHS is NP-complete

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY, the problem
  restricted here.
- D. Král', J. Kratochvíl, Zs. Tuza and G. J. Woeginger, "Complexity of coloring graphs without
  forbidden induced subgraphs", Graph-Theoretic Concepts in Computer Science (WG 2001), Lecture
  Notes in Computer Science 2204 (2001), 254-262, doi:10.1007/3-540-45477-2_23.
- T. Emden-Weinert, S. Hougardy and B. Kreuter, "Uniquely colourable graphs and the hardness of
  colouring graphs of large girth", Combinatorics, Probability and Computing 7 (1998), 375-386,
  doi:10.1017/S0963548398003678.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4C5Free

/-- **3-COLORABILITY OF (C4, C5)-FREE GRAPHS is NP-complete.** The forbidden cycles are induced
cycles of length four or five. The decision problem belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it. -/
public theorem threeColorabilityC4C5Free_npComplete :
    Cslib.Complexity.NPComplete threeColorabilityC4C5FreeDec :=
  Cslib.Complexity.NPComplete.mk threeColorabilityC4C5Free_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeColorabilityC4C5Free)

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4C5Free
