/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.QuadraticPeriodHalvesAtTwentyThreeFortySevenSeventyOne
meta import MathlibExt.NumberTheory.QuadraticPeriodHalvesAtTwentyThreeFortySevenSeventyOne
import Mathlib.RingTheory.RootsOfUnity.Complex

#print axioms MetaMathlibExt.quadratic_period_factors_at_twenty_three_forty_seven_and_seventy_one

namespace QuadraticPeriodHalvesTest
open MetaMathlibExt MetaMathlibExt.OnoPeriods

#guard p 0 = 23 ∧ half 0 = 11 ∧ c 0 = 6 ∧ height 0 = 4
#guard (residues 0).card = 11 ∧ (set 0 true).card = 11 ∧ (set 0 false).card = 11
#guard coeffs 0 2 = (-2, 1) ∧ coeffs 0 30 = (0, 0)

/-- The coefficient bound of the theorem at $p=23$, for the root $e^{2\pi i/23}$. -/
example : ∀ j : Fin (half 0 + 1),
    max (coeffs 0 j.val).1.natAbs (coeffs 0 j.val).2.natAbs ≤ height 0 :=
  (quadratic_period_factors_at_twenty_three_forty_seven_and_seventy_one 0 _
    (Complex.isPrimitiveRoot_exp (p 0) (Fact.out : (p 0).Prime).ne_zero)).2.2.2.1

end QuadraticPeriodHalvesTest
