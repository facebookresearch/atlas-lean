/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannEnergy

/-!
# Dissipation without forcing

Test both energy estimates for a unit step from data with weak gradient.
-/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

example {U : Set (E 3)} {x y : ScalarL2 U} {d g : Grad U}
    (e : IsStep 1 x 0 y g) (hx : HasGradient x d) : ‖g‖ ≤ ‖x‖ ∧ ‖g‖ ≤ ‖d‖ := by
  have ht : IsStep (1 * 1) x 0 y g := by simpa
  have h := ht.energy one_pos one_pos le_rfl
  have h' := ht.gradient_energy one_pos one_pos hx
  simp only [one_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, inv_one, one_smul] at h h'
  constructor
  · nlinarith [norm_nonneg x, sq_nonneg ‖y - x‖, sq_nonneg ‖y‖]
  · nlinarith [norm_nonneg d, sq_nonneg ‖y - x‖]
