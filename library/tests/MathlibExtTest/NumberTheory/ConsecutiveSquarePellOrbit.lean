/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConsecutiveSquarePellOrbit

open MathlibExt.NumberTheory

example : normThreeOrbit 1 = (27, 11) := rfl
example : normThreeOrbit 2 = (267, 109) := rfl

example : MetaMathlibExt.pellSixNormThreePoint (false, ((2 : ℕ) : ℤ)) = (267, 109) := by
  rw [← normThreeOrbit_eq_pellSixNormThreePoint 2]
  rfl

#print axioms normThreeOrbit_eq_pellSixNormThreePoint
#print axioms consecutive_squares_iff_pell_orbit
