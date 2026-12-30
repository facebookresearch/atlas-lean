/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDensityFourCert

/-!
# The four-dimensional Cohn–Elkies certificate: API checks

The certificate is the bridge's own named statement at `0.13126`, the two Table 3 bounds of the
Wanted file follow from periodic approximation alone, and every public theorem uses only the
standard axioms (the kernel checks of the certificate add none).
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDensityFourCert

open MathlibExt.Geometry.SpherePackingDensityFourCert
open MathlibExt.Geometry.SpherePackingDensityFourBridge
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open scoped SchwartzMap

noncomputable section

/-- The certificate is the bridge's named statement, unfolded. -/
example : CohnElkiesCert4 (13126 / 100000) = ∃ f : 𝓢(Space, ℂ),
    (∀ y : Space, 1 ≤ ‖y‖ → (f y).re ≤ 0) ∧
      (∀ ξ : Space, 0 ≤ (FourierTransform.fourier (⇑f) ξ).re) ∧
        0 < (FourierTransform.fourier (⇑f) 0).re ∧
          (f 0).re ≤ 16 * (13126 / 100000) * (FourierTransform.fourier (⇑f) 0).re := rfl

example : CohnElkiesCert4 (13126 / 100000) := cohnElkiesCert4

example (happrox : periodicApproximation) : upperBound_CE2003_new :=
  upperBound_CE2003_new_of_approx happrox

example (happrox : periodicApproximation) : upperBound_CE2003_Rogers :=
  upperBound_CE2003_Rogers_of_approx happrox

/-- info: 'MathlibExt.Geometry.SpherePackingDensityFourCert.cohnElkiesCert4' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cohnElkiesCert4

/-- info: 'MathlibExt.Geometry.SpherePackingDensityFourCert.sosCheck_Q' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sosCheck_Q

/-- info: 'MathlibExt.Geometry.SpherePackingDensityFourCert.sosCheck_P' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sosCheck_P

/-- info: 'MathlibExt.Geometry.SpherePackingDensityFourCert.ratio_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ratio_check

/-- info: 'MathlibExt.Geometry.SpherePackingDensityFourCert.upperBound_CE2003_new_of_approx'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upperBound_CE2003_new_of_approx

/-- info: 'MathlibExt.Geometry.SpherePackingDensityFourCert.upperBound_CE2003_Rogers_of_approx'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upperBound_CE2003_Rogers_of_approx

end

end MathlibExtTest.Geometry.SpherePackingDensityFourCert
