/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Basic

/-!
# SAT reduces to flip distance of point-set triangulations

Reduce from vertex cover. A cap of nested barriers protects each possible cover vertex.
A pair of short chains must change its bridges for each source edge. Without access to
one of the two corresponding vertices this costs more than the entire flip allowance.
Conversely, opening the caps of a cover permits the changes within that allowance.

`Hardness.correct` proves agreement for clean coefficients, `2 ≤ n`, `k ≤ n`, and a
payload with exactly one bit per pair.
`Hardness.Code.fromCover` computes the two drawings and handles all remaining words.

Source:
A. Lubiw and V. Pathak, "Flip distance between two triangulations of a point set is
NP-complete", Computational Geometry 49 (2015), 17-23, doi:10.1016/j.comgeo.2014.11.001
(Theorem 2);
A. Pilz, "Flip distance between triangulations of a planar point set is APX-hard",
Computational Geometry 47 (2014), 589-604, doi:10.1016/j.comgeo.2014.01.001
(Lemmas 9 and 10, point sets in general position).
-/

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation

open Cslib.Complexity.Karp

/-- **SAT reduces to FLIP DISTANCE OF POINT-SET TRIANGULATIONS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Lubiw and Pathak (2015), Theorem 2; Pilz (2014), point sets
in general position. -/
public theorem satDec_polyManyOneRed_flipDistancePointSetTriangulation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec flipDistancePointSetTriangulationDec := by
  exact ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans Hardness.Code.fromCover

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation
