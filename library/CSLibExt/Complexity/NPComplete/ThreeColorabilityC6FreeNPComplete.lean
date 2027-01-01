/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeHardness
import CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 3-COLORABILITY OF C6-FREE GRAPHS is NP-complete

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY.
- M. Kamiński and V. V. Lozin, "Coloring edges and vertices of graphs without short or long
  cycles", Contributions to Discrete Mathematics 2 (2007), 61-66,
  doi:10.55016/ojs/cdm.v2i1.61890, Theorem 2.3.
- D. Král', J. Kratochvíl, Zs. Tuza and G. J. Woeginger, "Complexity of coloring graphs without
  forbidden induced subgraphs", Graph-Theoretic Concepts in Computer Science (WG 2001), Lecture
  Notes in Computer Science 2204 (2001), 254-262, doi:10.1007/3-540-45477-2_23.
- P. A. Golovach, M. Johnson, D. Paulusma and J. Song, "A survey on the computational complexity
  of coloring graphs with forbidden subgraphs", Journal of Graph Theory 84 (2017), 331-363,
  doi:10.1002/jgt.22028, Section 2.1 (before Theorem 4; arXiv:1407.1482v8).
- ISGCI (Information System on Graph Classes and their Inclusions), class $C_6$-free (gc_436),
  problem 3-Colourability: NP-complete [Král' et al. 2001].
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC6Free

/-- **3-COLORABILITY OF C6-FREE GRAPHS is NP-complete.** The forbidden six-cycle is an induced
cycle. The decision problem belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. -/
public theorem threeColorabilityC6Free_npComplete :
    Cslib.Complexity.NPComplete threeColorabilityC6FreeDec :=
  Cslib.Complexity.NPComplete.mk threeColorabilityC6Free_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeColorabilityC6Free)

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC6Free
