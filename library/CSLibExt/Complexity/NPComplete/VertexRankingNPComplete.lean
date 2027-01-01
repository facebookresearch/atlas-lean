/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VertexRankingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.VertexRankingHardness
import CSLibExt.Complexity.NPComplete.VertexRankingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# VERTEX RANKING is NP-complete

## References

- H. L. Bodlaender, J. S. Deogun, K. Jansen, T. Kloks, D. Kratsch, H. Müller and Zs. Tuza,
  "Rankings of graphs", SIAM Journal on Discrete Mathematics 11(1) (1998), 168-181,
  doi:10.1137/S0895480195282550.
- A. Pothen, "The complexity of optimal elimination trees", Technical Report CS-88-13,
  Department of Computer Science, Pennsylvania State University (1988).
- I. Karpas, O. Neiman and S. Smorodinsky, "On vertex rankings of graphs and its relatives",
  Discrete Mathematics 338(8) (2015), 1460-1467, doi:10.1016/j.disc.2015.03.008,
  arXiv:1609.06111 (definition, Section 1).
-/

namespace MetaMathlibExt.Complexity.NPComplete.VertexRanking

/-- **VERTEX RANKING is NP-complete.** The decision problem belongs to NP, and every decision
problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem vertexRanking_npComplete : Cslib.Complexity.NPComplete vertexRankingDec :=
  Cslib.Complexity.NPComplete.mk vertexRanking_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_vertexRanking)

end MetaMathlibExt.Complexity.NPComplete.VertexRanking
