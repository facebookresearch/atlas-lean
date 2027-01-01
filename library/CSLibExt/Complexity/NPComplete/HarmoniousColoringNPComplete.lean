/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HarmoniousColoringDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.HarmoniousColoring
import CSLibExt.Complexity.NPComplete.HarmoniousColoringMemNP

/-!
# HARMONIOUS COLORING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring

/-- **HARMONIOUS COLORING is NP-complete.** The decision problem on bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: J. E. Hopcroft and M. S. Krishnamoorthy, "On the harmonious coloring of graphs", SIAM
Journal on Algebraic and Discrete Methods 4 (1983), 306-311, doi:10.1137/0604032. -/
public theorem harmoniousColoring_npComplete :
    Cslib.Complexity.NPComplete harmoniousColoringDec :=
  Cslib.Complexity.NPComplete.mk harmoniousColoring_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_harmoniousColoring)

end MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring
