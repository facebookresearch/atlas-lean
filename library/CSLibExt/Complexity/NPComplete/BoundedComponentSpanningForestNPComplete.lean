/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForest
import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestMemNP

/-!
# BOUNDED COMPONENT SPANNING FOREST is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest

/-- **BOUNDED COMPONENT SPANNING FOREST is NP-complete.** The decision problem on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND10] BOUNDED COMPONENT SPANNING FOREST;
F. O. Hadlock, "Minimum spanning forests of bounded trees", Proceedings of the 5th Southeastern
Conference on Combinatorics, Graph Theory and Computing, Utilitas Mathematica (1974), 449-460;
M. E. Dyer and A. M. Frieze, "On the complexity of partitioning graphs into connected subgraphs",
Discrete Applied Mathematics 10 (1985), 139-153, doi:10.1016/0166-218X(85)90008-3. -/
public theorem boundedComponentSpanningForest_npComplete :
    Cslib.Complexity.NPComplete boundedComponentSpanningForestDec :=
  Cslib.Complexity.NPComplete.mk boundedComponentSpanningForest_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_boundedComponentSpanningForest)

end MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest
