/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalColoringDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TotalColoring
import CSLibExt.Complexity.NPComplete.TotalColoringMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TOTAL COLORING is NP-complete

## Sources

- A. Sánchez-Arroyo, "Determining the total colouring number is NP-hard", Discrete Mathematics
  78 (1989), 315-319, doi:10.1016/0012-365X(89)90187-8.
- C. J. H. McDiarmid and A. Sánchez-Arroyo, "Total colouring regular bipartite graphs is
  NP-hard", Discrete Mathematics 124 (1994), 155-162, doi:10.1016/0012-365X(92)00058-Y.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoring

/-- **TOTAL COLORING is NP-complete.** The positive bound on the number of colors for vertices
and edges is part of the input. The decision problem belongs to NP, and every decision problem
in NP has a polynomial-time many-one reduction to it. -/
public theorem totalColoring_npComplete : Cslib.Complexity.NPComplete totalColoringDec :=
  Cslib.Complexity.NPComplete.mk totalColoring_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_totalColoring)

end MetaMathlibExt.Complexity.NPComplete.TotalColoring
