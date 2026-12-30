/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationMemNP

/-!
# FLIP DISTANCE OF POINT-SET TRIANGULATIONS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation

/-- **FLIP DISTANCE OF POINT-SET TRIANGULATIONS is NP-complete.**

Source: A. Lubiw and V. Pathak, "Flip distance between two triangulations of a point set is
NP-complete", Computational Geometry 49 (2015), 17-23, doi:10.1016/j.comgeo.2014.11.001 (Theorem
2). A. Pilz, "Flip distance between triangulations of a planar point set is APX-hard",
Computational Geometry 47 (2014), 589-604, doi:10.1016/j.comgeo.2014.01.001 (Lemmas 9 and 10,
point sets in general position). -/
public theorem flipDistancePointSetTriangulation_npComplete :
    Cslib.Complexity.NPComplete flipDistancePointSetTriangulationDec :=
  Cslib.Complexity.NPComplete.mk flipDistancePointSetTriangulation_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_flipDistancePointSetTriangulation)

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation
