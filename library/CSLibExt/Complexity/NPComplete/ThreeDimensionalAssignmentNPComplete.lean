/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentDefs
import CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentMemNP
import CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentSatDecPolyManyOneRedThreeDimensionalAssignment
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 3-DIMENSIONAL ASSIGNMENT is NP-complete

This module proves `threeDimensionalAssignment_npComplete`: 3-DIMENSIONAL ASSIGNMENT is
NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment

/-- **3-DIMENSIONAL ASSIGNMENT is NP-complete.** The decision problem 3-DIMENSIONAL ASSIGNMENT
belongs to NP, and every decision problem $L$ in NP has a polynomial-time many-one reduction to
it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/set-systems-and-location/`
`covering-packing-and-exact-cover-of-set-systems/3-dimensional-matching/`
`3-dimensional-assignment/3-dimensional-assignment-is-np-complete.md`,
which credits [P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (entry
MINIMUM 3-DIMENSIONAL ASSIGNMENT (weighted version of 3-DIMENSIONAL
MATCHING))][crescenzi2000compendium] (not read; unverified), [Y. Crama and F. C. R. Spieksma,
*Approximation algorithms for three-dimensional assignment problems with triangle
inequalities*][crama1992approximation] (not read; unverified) and [R. M. Karp, *Reducibility among
combinatorial problems* (3-DIMENSIONAL MATCHING)][karp1972reducibility] (not read; unverified). -/
public theorem threeDimensionalAssignment_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete threeDimensionalAssignmentDec :=
  ⟨threeDimensionalAssignment_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeDimensionalAssignment⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment
