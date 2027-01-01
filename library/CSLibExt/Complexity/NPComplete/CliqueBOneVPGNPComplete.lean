/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CliqueBOneVPGDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CliqueBOneVPGMemNP
import CSLibExt.Complexity.NPComplete.CliqueBOneVPGSatDecPolyManyOneRedCliqueBOneVPG

/-!
# CLIQUE on B₁-VPG graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueBOneVPG

/-- **CLIQUE on B₁-VPG graphs is NP-complete.** The decision problem on bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. Middendorf and F. Pfeiffer, "The max clique problem in classes of string-graphs",
Discrete Mathematics 108 (1992), 365-372, doi:10.1016/0012-365X(92)90688-C. recorded in S.
Felsner, K. Knauer, G. B. Mertzios and T. Ueckerdt, "Intersection graphs of L-shapes and
segments in the plane", Discrete Applied Mathematics 206 (2016), doi:10.1016/j.dam.2016.01.028,
Section 1. A. Asinowski, E. Cohen, M. C. Golumbic, V. Limouzy, M. Lipshteyn and M. Stern,
"Vertex intersection graphs of paths on a grid", Journal of Graph Algorithms and Applications
16(2) (2012), 129-150, doi:10.7155/jgaa.00253 (the class $B_1-VPG$). M. R. Garey and D. S.
Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman
(1979), problem [GT19] CLIQUE. -/
public theorem cliqueBOneVPG_npComplete :
    Cslib.Complexity.NPComplete cliqueBOneVPGDec :=
  Cslib.Complexity.NPComplete.mk cliqueBOneVPG_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cliqueBOneVPG)

end MetaMathlibExt.Complexity.NPComplete.CliqueBOneVPG
