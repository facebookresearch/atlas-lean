/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphGrundyNumberingDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.GraphGrundyNumberingHardness
import CSLibExt.Complexity.NPComplete.GraphGrundyNumberingMemNP

/-!
# GRAPH GRUNDY NUMBERING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering

/-- **GRAPH GRUNDY NUMBERING is NP-complete.** The decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT56] GRAPH GRUNDY NUMBERING. J. van Leeuwen,
"Having a Grundy-numbering is NP-complete", Report No. 207, Computer Science Department,
Pennsylvania State University (1976). A. S. Fraenkel, "Planar kernel and Grundy with d ≤ 3, d_out
≤ 2, d_in ≤ 2 are NP-complete", Discrete Applied Mathematics 3 (1981), 257-262,
doi:10.1016/0166-218X(81)90003-2. -/
public theorem graphGrundyNumbering_npComplete :
    Cslib.Complexity.NPComplete graphGrundyNumberingDec :=
  Cslib.Complexity.NPComplete.mk graphGrundyNumbering_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_graphGrundyNumbering)

end MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering
