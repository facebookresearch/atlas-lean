/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalizationDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Board

/-!
# SAT reduces to maximum area polygonalization

Pass through dense CNF and pad the clauses into a rectangular
array. A fixed table of switches and wires gives a spanning path
problem equivalent to the cell constraints. Pairs of nearby points
replace the ports of the drawing. Two distant anchors force the two
attachments to the small points in a polygon meeting the threshold.
This leaves one pocket whose area measures the remaining deficit.

The reduction produces well-formed instances with integer coordinates
and a rational threshold. Both the dense conversion and the table
transduction preserve the decision on arbitrary input words.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization

open MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming (ratVal)
open MetaMathlibExt.Complexity.NPComplete.MinimumAreaPolygonalization
  (MinimumAreaPolygonalizationInstance WellFormed point twiceSignedArea)

/-- **SAT reduces to MAXIMUM AREA POLYGONALIZATION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Fekete (2000), Theorem 4.1. -/
public theorem satDec_polyManyOneRed_maximumAreaPolygonalization :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumAreaPolygonalizationDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans Layout.Streets.dense

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
