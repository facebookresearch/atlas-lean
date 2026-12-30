/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineSatDecPolyManyOneRedThreeColorabilityGirthNine
import CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 3-COLORABILITY OF GRAPHS OF GIRTH AT LEAST 9 is NP-complete

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
- M. Kamiński and V. V. Lozin, "Coloring edges and vertices of graphs without short or long
  cycles", Contributions to Discrete Mathematics 2 (2007), 61-66,
  doi:10.55016/ojs/cdm.v2i1.61890, Theorem 2.3.
- T. Emden-Weinert, S. Hougardy and B. Kreuter, "Uniquely colourable graphs and the hardness of
  colouring graphs of large girth", Combinatorics, Probability and Computing 7 (1998), 375-386,
  doi:10.1017/S0963548398003678.
- P. A. Golovach, M. Johnson, D. Paulusma and J. Song, "A survey on the computational complexity
  of coloring graphs with forbidden subgraphs", Journal of Graph Theory 84 (2017), 331-363,
  doi:10.1002/jgt.22028, Section 2.1 and Theorem 4 (arXiv:1407.1482v8).
- ISGCI (Information System on Graph Classes and their Inclusions), class girth >=9 (gc_1225),
  problem 3-Colourability: NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityGirthNine

/-- **3-COLORABILITY OF GRAPHS OF GIRTH AT LEAST 9 is NP-complete.** The graph has no cycle of
length less than nine. The decision problem belongs to NP, and every decision problem in NP has
a polynomial-time many-one reduction to it. -/
public theorem threeColorabilityGirthNine_npComplete :
    Cslib.Complexity.NPComplete threeColorabilityGirthNineDec :=
  Cslib.Complexity.NPComplete.mk threeColorabilityGirthNine_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeColorabilityGirthNine)

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityGirthNine
