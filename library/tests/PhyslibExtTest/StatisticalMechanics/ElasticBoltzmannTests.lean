/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.StatisticalMechanics.ElasticBoltzmann

open Boltzmann MeasureTheory
open scoped NNReal

-- The zero-speed convention does not evaluate the kernel outside its domain.
example (B : Kernel) (v : Velocity) (σ : Direction) : rate B ((v, v), σ) = 0 := by
  simp [rate]

example (v : Velocity) (σ : Direction) : reverseCollision ((v, v), σ) = ((v, v), σ) := by
  have h : (1 / 2 : ℝ) • (v + v) = v := by rw [← two_smul ℝ v, smul_smul]; norm_num
  simp only [reverseCollision, post, pair, direction, h, sub_self, norm_zero, zero_smul,
    smul_zero, add_zero, sub_zero, ↓reduceIte, Subtype.coe_eta]

-- At nonzero speed the rate for hard spheres is exactly the incident speed.
example (v w : Velocity) (h : v ≠ w) (σ : Direction) :
    rate hardSpheres ((v, w), σ) = ‖v - w‖ := by
  simp only [rate, dite_eq_left (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
  rfl

-- The vacuum has an absolutely convergent integral and solves the homogeneous equation.
example (B : Kernel) (t : ℝ) (v : Velocity) : SatisfiesAt B (fun _ _ => 0) t v := by
  constructor
  · change Integrable (fun x : Velocity × Direction => collisionIntegrand B (fun _ => 0) v x.1 x.2)
      (volume.prod surface)
    simp [collisionIntegrand]
  · simpa [collisionOperator, collisionIntegrand] using hasDerivAt_const t (0 : ℝ)

example (B : Kernel) (M : ℝ≥0) (h : ∀ x, B.value x ≤ M) : HasCutoff B 0 :=
  hasCutoff_of_bounded B M h

example : HasCutoff hardSpheres 1 := hardSpheres_hasCutoff

example : MeasurePreserving reverseCollision collisionMeasure collisionMeasure :=
  measurePreserving_reverseCollision
