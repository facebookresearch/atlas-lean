/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PDivisibleIntegralTateProjections

/-!
# Checks for integral Tate projections
-/

open CategoryTheory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.AlgebraicallyClosedPadicTests
open MathlibExt.AlgebraicGeometry.PDivisibleGroupSchemes
open MathlibExt.AlgebraicGeometry.PDivisibleGeometricTateModels
open MathlibExt.AlgebraicGeometry.PDivisibleHodgeTateRealizationModels
open WantedExt.AlgebraicGeometry.PDivisibleHodgeTateRealization
open scoped CategoryTheory.MonObj

variable (p : ℕ) [Fact p.Prime] (C : FieldTest p)
  (G : PDivisibleGroup (IntegralScheme p C) p) (n : ℕ) (x : Tate p C G)

-- Restriction recovers the projection in the torsion subgroup, not just in its ambient group.
example : finiteToTorsion p _ G (genericTest p C) n (Additive.ofMul
    (genericToBase p C ≫ ((integralTateFiniteProjections p C G).point n x).val)) =
    projection p _ G (genericTest p C) n x :=
  Subtype.ext ((integralTateFiniteProjections p C G).point n x).property

-- Division down to level zero gives the identity for every Tate point.
example : ((integralTateFiniteProjections p C G).point n x).val ≫ G.divide n 0 = 1 := by
  refine ((integralTateFiniteProjections p C G).division n 0 x).trans ?_
  apply (cancel_mono G.zero.some.hom).mp
  exact toUnit_unique _ _

example : ((integralTateFiniteProjections p C G).point n x).val *
    ((integralTateFiniteProjections p C G).point n (-x)).val = 1 := by
  rw [← (integralTateFiniteProjections p C G).addition, add_neg_cancel,
    (integralTateFiniteProjections p C G).zero]

#print axioms integralTateFiniteProjections
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.PDivisibleIntegralTateProjections
