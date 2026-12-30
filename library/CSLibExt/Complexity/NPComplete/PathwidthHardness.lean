/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathwidthMemNP
public import CSLibExt.Computability.CookLevin
import
  CSLibExt.Complexity.NPComplete.PathwidthChordalGraphsSatDecPolyManyOneRedPathwidthChordalGraphs

/-!
# SAT reduces to PATHWIDTH

The CLIQUE reduction in `PathwidthChordalGraphs` produces either the empty string or a
well-formed chordal instance. On this range, dropping the chordality check preserves the answer.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Pathwidth

open BitstringEncoding PathwidthChordalGraphs

/-- **SAT reduces to PATHWIDTH.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Ohtsuki, Mori, Kuh, Kashiwabara and Fujisawa (1979);
Kashiwabara and Fujisawa (1979). -/
public theorem satDec_polyManyOneRed_pathwidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pathwidthDec := by
  refine satDec_polyManyOneRed_of_chordal_agreement rfl fun i hi => ?_
  have hi' : WellFormed i := ⟨hi.1, hi.2.2⟩
  simp [pathwidthChordalGraphsDec, pathwidthDec, bitDecode_bitEncode, hi, hi']

end MetaMathlibExt.Complexity.NPComplete.Pathwidth
