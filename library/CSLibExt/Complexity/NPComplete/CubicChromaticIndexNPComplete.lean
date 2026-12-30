/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CubicChromaticIndexMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CubicChromaticIndexHardness

/-!
# CHROMATIC INDEX 3 OF CUBIC GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CubicChromaticIndex

/-- **CHROMATIC INDEX 3 OF CUBIC GRAPHS is NP-complete.** The decision problem on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY and open problem
[OPEN5] CHROMATIC INDEX. I. Holyer, "The NP-completeness of edge-coloring", SIAM Journal on
Computing 10(4) (1981), 718-720, doi:10.1137/0210055. -/
public theorem cubicChromaticIndex_npComplete :
    Cslib.Complexity.NPComplete cubicChromaticIndexDec :=
  Cslib.Complexity.NPComplete.mk cubicChromaticIndex_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cubicChromaticIndex)

end MetaMathlibExt.Complexity.NPComplete.CubicChromaticIndex
