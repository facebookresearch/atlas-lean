/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoveringByCliquesDefs
import CSLibExt.Complexity.NPComplete.CoveringByCliquesHardness
import CSLibExt.Complexity.NPComplete.CoveringByCliquesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # COVERING BY CLIQUES is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringByCliques

/-- **COVERING BY CLIQUES is NP-complete.** The COVERING BY CLIQUES decision problem over bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT17] COVERING BY CLIQUES; L. T. Kou, L. J.
Stockmeyer, and C. K. Wong, "Covering edges by cliques with regard to keyword conflicts and
intersection graphs", Communications of the ACM 21 (1978), 135-139, doi:10.1145/359340.359346;
J. Orlin, "Contentment in graph theory: covering graphs with cliques", Indagationes Mathematicae
(Proceedings) 80 (1977), 406-424, doi:10.1016/1385-7258(77)90055-5. -/
public theorem coveringByCliques_npComplete :
    Cslib.Complexity.NPComplete coveringByCliquesDec :=
  Cslib.Complexity.NPComplete.mk coveringByCliques_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_coveringByCliques)

end MetaMathlibExt.Complexity.NPComplete.CoveringByCliques
