/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.VerticalRealAbsolute

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open ModelLineMetrics NonarchimedeanChernModels DivisorialModels

example {Z : Scheme.{0}} [IsIntegral Z] [IsLocallyNoetherian Z]
    (y : Z) [IsDiscreteValuationRing (Z.presheaf.stalk y)]
    (t : Z.presheaf.stalk y) (ht : Irreducible t) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ w : AbsoluteValue Z.functionField ℝ, ∀ n : ℕ,
      w (algebraMap (Z.presheaf.stalk y) Z.functionField (t ^ n)) = r ^ n := by
  obtain ⟨w, _, _, _, hw⟩ := stalk_absolute y (RingEquiv.refl Z.functionField) r hr hr1
  have he : w (algebraMap (Z.presheaf.stalk y) Z.functionField t) = r := hw t ht
  exact ⟨w, fun n ↦ by rw [map_pow, map_pow, he]⟩
