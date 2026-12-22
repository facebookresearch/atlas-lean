/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentDefs

/-!
# The reduction from SAT to 3-DIMENSIONAL ASSIGNMENT

This module states the polynomial-time many-one reduction from SAT. The instance and decision
problem are defined in `CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentDefs`.
`CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentMemNP` proves membership in NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment

/-- **SAT reduces to 3-DIMENSIONAL ASSIGNMENT.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM 3-DIMENSIONAL ASSIGNMENT; Crama
and Spieksma (1992); Karp (1972). -/
public theorem_wanted satDec_polyManyOneRed_threeDimensionalAssignment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeDimensionalAssignmentDec

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment
