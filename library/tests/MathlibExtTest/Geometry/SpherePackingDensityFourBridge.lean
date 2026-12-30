/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDensityFourBridge

/-!
# Four-dimensional density bounds from the Cohn–Elkies bound: API checks

Consumers with the exact binders of the public statements, a check that the two bounds are the
Wanted file's own statements, and an axiom audit of every public theorem.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDensityFourBridge

open MathlibExt.Geometry.SpherePackingDensityFourBridge
open MathlibExt.Geometry.SpherePackingDensityFourWanted

noncomputable section

/-- The bridge targets are the Wanted file's statements, unfolded. -/
example : upperBound_CE2003_new =
    (spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13126 : ℝ) / 100000))) := rfl

example (hcert : CohnElkiesCert4 (13126 / 100000)) (happrox : periodicApproximation) :
    upperBound_CE2003_new := upperBound_CE2003_new_of hcert happrox

example (hcert : CohnElkiesCert4 (13126 / 100000)) (happrox : periodicApproximation) :
    upperBound_CE2003_Rogers := upperBound_CE2003_Rogers_of hcert happrox

example {δ : ℝ} (hcert : CohnElkiesCert4 δ) {P : Packing} (hP : P.IsPeriodic) :
    upperDensity P ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) :=
  upperDensity_le_of_cohnElkiesCert hcert hP

/-- info: 'MathlibExt.Geometry.SpherePackingDensityFourBridge.latticeDet_scaleEquiv' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms latticeDet_scaleEquiv

/-- info:
'MathlibExt.Geometry.SpherePackingDensityFourBridge.upperDensity_eq_zero_of_centers_eq_empty'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upperDensity_eq_zero_of_centers_eq_empty

/-- info: 'MathlibExt.Geometry.SpherePackingDensityFourBridge.upperDensity_le_of_cohnElkiesCert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upperDensity_le_of_cohnElkiesCert

/-- info:
'MathlibExt.Geometry.SpherePackingDensityFourBridge.spherePackingDensity4_le_of_cohnElkiesCert'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spherePackingDensity4_le_of_cohnElkiesCert

/-- info: 'MathlibExt.Geometry.SpherePackingDensityFourBridge.upperBound_CE2003_new_of' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upperBound_CE2003_new_of

/-- info: 'MathlibExt.Geometry.SpherePackingDensityFourBridge.upperBound_CE2003_Rogers_of_new'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upperBound_CE2003_Rogers_of_new

/-- info: 'MathlibExt.Geometry.SpherePackingDensityFourBridge.upperBound_CE2003_Rogers_of' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upperBound_CE2003_Rogers_of

end

end MathlibExtTest.Geometry.SpherePackingDensityFourBridge
