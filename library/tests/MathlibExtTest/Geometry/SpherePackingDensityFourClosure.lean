/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDensityFourClosure
public import MathlibExt.Geometry.SpherePackingDensityFourLowerBoundDLOV2014Wanted

/-!
# Four-dimensional sphere-packing bounds: closure checks

The four proved entries of `SpherePackingDensityFourWanted`, checked against their unfolded
statements, and an axiom audit of each.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDensityFourClosure

open MathlibExt.Geometry.SpherePackingDensityFourWanted

noncomputable section

example : spherePackingDensity4 ≤
    ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13126 : ℝ) / 100000)) := upperBound_CE2003_new_wanted

example : spherePackingDensity4 ≤
    ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13127 : ℝ) / 100000)) := upperBound_CE2003_Rogers_wanted

example : ENNReal.ofReal (Real.pi ^ 2 / 16) ≤ spherePackingDensity4 := lowerBound_dLOV2014_wanted

example : periodicApproximation := periodicApproximation_wanted

/-- info:
'MathlibExt.Geometry.SpherePackingDensityFourWanted.upperBound_CE2003_new_wanted' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upperBound_CE2003_new_wanted

/-- info:
'MathlibExt.Geometry.SpherePackingDensityFourWanted.upperBound_CE2003_Rogers_wanted' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upperBound_CE2003_Rogers_wanted

/-- info:
'MathlibExt.Geometry.SpherePackingDensityFourWanted.lowerBound_dLOV2014_wanted' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowerBound_dLOV2014_wanted

/-- info:
'MathlibExt.Geometry.SpherePackingDensityFourWanted.periodicApproximation_wanted' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms periodicApproximation_wanted

end

end MathlibExtTest.Geometry.SpherePackingDensityFourClosure
