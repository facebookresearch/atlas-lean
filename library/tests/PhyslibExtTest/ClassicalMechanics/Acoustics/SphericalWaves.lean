/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.ClassicalMechanics.Acoustics.SphericalWaves
import MathlibExt.Analysis.InnerProductSpace.InvNormHarmonic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Spherical waves with a singular centre

Test the representation on the potential `t / r` for every positive sound speed.

## i. Overview

At nonzero times this potential has no finite limit as the radius tends to zero. The wave
hypothesis follows from harmonicity in space and linearity in time, without a centre condition.

## ii. Key results

- The example checks both phase arguments, the regularity of both profiles and all real times.

## iii. Table of contents

- A. A potential singular at the centre

## iv. References

- `MathlibExt.Analysis.laplacian_inv_norm_eq_zero` for harmonicity off the origin.
-/

open InnerProductSpace Laplacian

/-! ## A. A potential singular at the centre -/

example {c : ℝ} (hc : 0 < c) :
    ∃ F G : ℝ → ℝ, ContDiff ℝ 2 F ∧ ContDiff ℝ 2 G ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → ∀ t : ℝ,
        t * ‖x‖⁻¹ = (F (t - ‖x‖ / c) + G (t + ‖x‖ / c)) / ‖x‖ := by
  apply Acoustics.spherical_sound_waves hc (h := fun p => p.2 * p.1⁻¹)
  · exact contDiffOn_snd.mul (contDiffOn_fst.inv fun _ hp => ne_of_gt hp)
  intro x hx t
  have hd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖⁻¹) x :=
    (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)
  change deriv (deriv fun s => s * ‖x‖⁻¹) t =
    c ^ 2 * Δ (t • (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖⁻¹)) x
  rw [laplacian_smul t hd, MathlibExt.Analysis.laplacian_inv_norm_eq_zero hx]
  simp [deriv_mul_const_field']
