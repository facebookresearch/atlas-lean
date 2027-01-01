/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.UnitDiscDirichletProblem
import MathlibExt.Analysis.Complex.PoissonIntegralDirichlet

/-!
# Tests for the Dirichlet problem on the unit disc

* A constant function solves the problem with the constant datum.
* The zero function does not solve the problem with the datum `1`.
* The Poisson extension of a datum continuous on the unit circle solves the problem with that
  datum read in polar coordinates.
-/

open Real MathlibExt.Analysis.Complex

example (c : ℝ) : SolvesUnitDiscDirichletProblem (fun _ => c) (fun _ => c) :=
  ⟨InnerProductSpace.harmonicContOnCl_const, fun _ _ => rfl⟩

example : ¬ SolvesUnitDiscDirichletProblem (fun _ => 1) (fun _ => 0) := by
  rintro ⟨-, h⟩
  have := h 0 ⟨by linarith [pi_pos], pi_pos.le⟩
  norm_num at this

example (u : ℂ → ℝ) (hu : ContinuousOn u (Metric.sphere 0 1)) :
    SolvesUnitDiscDirichletProblem (fun θ => u ⟨cos θ, sin θ⟩)
      (Complex.poissonExtension u 0 1) := by
  obtain ⟨hharm, heq⟩ := Complex.dirichletProblem_poissonExtension zero_lt_one hu
  refine ⟨hharm, fun θ _ => heq ?_⟩
  have h : (⟨cos θ, sin θ⟩ : ℂ) = Complex.exp (θ * Complex.I) := by
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Metric.mem_sphere, dist_zero_right, h, Complex.norm_exp_ofReal_mul_I]
