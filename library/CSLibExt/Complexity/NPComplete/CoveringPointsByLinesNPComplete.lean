/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CoveringPointsByLinesDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CoveringPointsByLinesHardness
import CSLibExt.Complexity.NPComplete.CoveringPointsByLinesMemNP

/-!
# COVERING POINTS BY LINES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines

/-- COVERING POINTS BY LINES is NP-complete for points in the plane with integer coordinates.

Source: N. Megiddo and A. Tamir, "On the complexity of locating linear facilities in the plane",
Operations Research Letters 1 (1982), 194-197, doi:10.1016/0167-6377(82)90039-6. P. K. Agarwal,
C. M. Procopiuc and K. R. Varadarajan, "Approximation algorithms for k-line center",
Algorithms - ESA 2002, LNCS 2461 (2002), 54-63, doi:10.1007/3-540-45749-6_9. -/
public theorem coveringPointsByLines_npComplete :
    Cslib.Complexity.NPComplete coveringPointsByLinesDec :=
  Cslib.Complexity.NPComplete.mk coveringPointsByLines_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_coveringPointsByLines)

end MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines
