/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua
-/
module

import
  MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicEvenResolutionQuotientFormula

/-!
# Tests for the cyclic-even H2 quotient formula
-/

noncomputable section

set_option autoImplicit false

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

example (A : Rep k G) (g : G) :
    H2 A ⟶
      (Rep.FiniteCyclicGroup.normHomCompSub A g).moduleCatLeftHomologyData.H :=
  cyclicEvenComparisonQuotientMap A g

example (A : Rep k G) (g : G) (z : cocycles₂ A) :
    cyclicEvenComparisonQuotientMap A g (H2π A z) =
      (Rep.FiniteCyclicGroup.normHomCompSub A g).moduleCatLeftHomologyData.π
        (cyclicTwoCocycleInvariant A g z) :=
  cyclicEvenComparisonQuotientMap_H2π A g z

end groupCohomology
