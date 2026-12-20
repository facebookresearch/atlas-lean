/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.PorousMedia.DarcyLaw
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Physlib.Mathematics.Calculus.Gradient

/-!
# Tests for Darcy's law with intrinsic permeability and hydraulic head

## i. Overview

The examples apply `WantedExt.Physics.darcy_law_hydraulic_head` in three cases: a hydrostatic
pressure drives no flux through an isotropic medium; under a uniform pressure the fluid drains
straight down through it, with specific discharge `k * ρ * g / μ`; and the flux through an
anisotropic medium with diagonal permeability `diag(1, 2, 3)` dissipates. Two more examples check
the general lemmas: the head gradient of a pressure that is linear in the first coordinate, and
the isotropic head identity for a negative permeability, which needs no sign condition.
-/

namespace PhyslibExtTest.FluidDynamics.PorousMedia.DarcyLaw

open Matrix

/-- A hydrostatic pressure `p₀ - ρ * g * z` drives no Darcy flux through an isotropic medium. -/
example {ρ μ g k p₀ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g) (hk : 0 < k)
    (x : EuclideanSpace ℝ (Fin 3)) :
    -(1 / μ) • toEuclideanLin (k • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (gradient (fun y : EuclideanSpace ℝ (Fin 3) => p₀ - ρ * g * y 2) x +
        (ρ * g) • EuclideanSpace.single 2 1) = 0 := by
  have hp : Differentiable ℝ fun y : EuclideanSpace ℝ (Fin 3) => p₀ - ρ * g * y 2 :=
    (differentiable_const p₀).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiable.const_mul (ρ * g))
  have hhead : (fun y : EuclideanSpace ℝ (Fin 3) => (p₀ - ρ * g * y 2) / (ρ * g) + y 2) =
      fun _ => p₀ / (ρ * g) := by
    funext y
    field_simp
    ring
  have h := (WantedExt.Physics.darcy_law_hydraulic_head hρ hμ hg _
    (PosSemidef.one.smul hk.le) _ hp).2 k hk rfl x
  beta_reduce at h
  rw [h, hhead, gradient_fun_const, smul_zero]

/-- Under a uniform pressure the fluid drains straight down through an isotropic medium, with
specific discharge `k * ρ * g / μ`. -/
example {ρ μ g k p₀ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g) (hk : 0 < k)
    (x : EuclideanSpace ℝ (Fin 3)) :
    -(1 / μ) • toEuclideanLin (k • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (gradient (fun _ : EuclideanSpace ℝ (Fin 3) => p₀) x +
        (ρ * g) • EuclideanSpace.single 2 1) =
      -(k * ρ * g / μ) • EuclideanSpace.single 2 1 := by
  have hhead : (fun y : EuclideanSpace ℝ (Fin 3) => p₀ / (ρ * g) + y 2) =
      fun y => y 2 + p₀ / (ρ * g) := by
    funext y
    ring
  have h := (WantedExt.Physics.darcy_law_hydraulic_head hρ hμ hg _
    (PosSemidef.one.smul hk.le) _ (differentiable_const p₀)).2 k hk rfl x
  beta_reduce at h
  rw [h, hhead, gradient_add_const, gradient_coord]

/-- The Darcy flux through an anisotropic medium with diagonal permeability `diag(1, 2, 3)`
dissipates. -/
example {ρ μ g : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g) (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hp : Differentiable ℝ p) (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (-(1 / μ) • toEuclideanLin (diagonal ![1, 2, 3])
        (gradient p x + (ρ * g) • EuclideanSpace.single 2 1))
      (gradient p x + (ρ * g) • EuclideanSpace.single 2 1) ≤ 0 :=
  (WantedExt.Physics.darcy_law_hydraulic_head hρ hμ hg _
    (PosSemidef.diagonal fun i => by fin_cases i <;> norm_num) p hp).1 x

/-- The head of the pressure `a * y 0 + b`, linear in the first coordinate, has gradient
`(ρ * g)⁻¹ • a • e_x + e_z`. -/
example {ρ g a b : ℝ} (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) => (a * y 0 + b) / (ρ * g) + y 2) x =
      (ρ * g)⁻¹ • a • EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1 := by
  have hx : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
  rw [FluidDynamics.PorousMedia.gradient_hydraulicHead ((hx.const_mul a).add_const b),
    gradient_add_const, gradient_const_mul a hx, gradient_coord]

/-- The isotropic head identity holds for the permeability `-2`, with no condition on the
viscosity. -/
example {ρ μ g : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hp : Differentiable ℝ p) (x : EuclideanSpace ℝ (Fin 3)) :
    -(1 / μ) • toEuclideanLin ((-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (gradient p x + (ρ * g) • EuclideanSpace.single 2 1) =
      -(-2 * ρ * g / μ) • gradient (fun y => p y / (ρ * g) + y 2) x :=
  FluidDynamics.PorousMedia.darcyFlux_isotropic (mul_pos hρ hg).ne' (hp x)

end PhyslibExtTest.FluidDynamics.PorousMedia.DarcyLaw
