/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Falconer1985

/-! # Check the distance-set proposition against its expanded signature -/

open MeasureTheory
open scoped ENNReal

example : FalconerDistanceSetWanted.falconer1985GeneralSufficiency =
    (∀ d : ℕ, 2 ≤ d → ∀ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E →
      ((d : ℝ≥0∞) + 1) / 2 < dimH E → 0 < volume (FalconerDistanceSet.distanceSet E)) := rfl

example {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : IsCompact E)
    (h : (3 : ℝ≥0∞) / 2 < dimH E) : 0 < volume (FalconerDistanceSet.distanceSet E) :=
  FalconerDistanceSetWanted.falconer1985GeneralSufficiency_holds 2 le_rfl E hE (by
    simpa only [Nat.cast_ofNat, show (2 : ℝ≥0∞) + 1 = 3 by norm_num] using h)
