/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ExtremeDistancesProduct
import Mathlib.Tactic.Linarith

/-!
# Test of the extreme-distance multiplicity bound

With error `1/8`, the asymptotic real-valued bound gives an integer inequality for the
unordered multiplicities: four times their product is at most five times the squared size.
-/

open MathlibExt.Geometry.ExtremeDistancesProductErdosProblem957Wanted

example : ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n →
    ∀ h : (distanceSet A).Nonempty,
      4 * distanceMultiplicity A ((distanceSet A).min' h) *
        distanceMultiplicity A ((distanceSet A).max' h) ≤ 5 * n ^ 2 := by
  filter_upwards [extremeDistanceMultiplicityProduct_holds (1 / 8) (by norm_num)] with n hn
  intro A hA h
  have hb := hn A hA h
  have hreal : (4 : ℝ) * distanceMultiplicity A ((distanceSet A).min' h) *
      distanceMultiplicity A ((distanceSet A).max' h) ≤ 5 * (n : ℝ) ^ 2 := by
    linarith only [hb]
  exact_mod_cast hreal
