/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThreeRotation.Poles

open ThreeRotation Real

-- The shortest word involving all three factors, with a reversed middle letter.
example :
    let w : FreeGroup (Fin 3) := FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 2
    ∃ a b c : ℝ, 0 < sin a ∧ sin (2 * a) = 0 ∧ sin (3 * b) = 0 ∧ sin (5 * c) = 0 ∧
      ∃ x z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, value w a b c x z = 0 := by
  intro w
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using exists_scalar Nat.prime_two Nat.prime_three (p := 2) (q := 3) (r := 5)
    (by decide) (by decide) w (by simp [w, weight]) (by simp [w, weight]) (by simp [w, weight])
