/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Physlib.Mathematics.Calculus.Gradient

/-!
# Darcy's law with intrinsic permeability and hydraulic head

The Darcy flux through a porous medium dissipates, and in an isotropic medium it is minus the
hydraulic conductivity times the gradient of the hydraulic head.

## i. Overview

A fluid of constant density `ρ > 0` and viscosity `μ > 0` flows through a porous medium in
`EuclideanSpace ℝ (Fin 3)`, under gravity `-g • e_z` with `g > 0`, where
`e_z = EuclideanSpace.single 2 1` points upward. For a constant positive semidefinite intrinsic
permeability matrix `K` and a differentiable pressure field `p`, the Darcy flux is
`q x = -(1 / μ) • K (∇p x + (ρ * g) • e_z)`, with `K` acting through `Matrix.toEuclideanLin`.

`WantedExt.Physics.darcy_law_hydraulic_head` proves two consequences. First, the flux has no
positive component along `∇p x + (ρ * g) • e_z`: the inner product of the two is
`-(1 / μ)` times the value of the quadratic form of `K` on that vector, and positive
semidefiniteness of `K` makes the form nonnegative. Second, for an isotropic medium `K = k • 1`,
the hydraulic head `h y = p y / (ρ * g) + y 2` has gradient `(ρ * g)⁻¹ • ∇p x + e_z`, so
`q x = -K_h • ∇h x` with hydraulic conductivity `K_h = k * ρ * g / μ`.

The proof of the second item goes through two general lemmas.
`FluidDynamics.PorousMedia.gradient_hydraulicHead` computes the gradient of the head at a point
where `p` is differentiable, for any real `ρ` and `g`, and
`FluidDynamics.PorousMedia.darcyFlux_isotropic` gives the head form of the isotropic flux for
every real `k` and `μ`, assuming only `ρ * g ≠ 0`. The theorem's hypothesis `0 < k` is the
physical condition of the source and is not needed for the identity.

The theorem keeps the full name of the wanted statement it proves, so that its page stays linked.

## ii. Key results

- `FluidDynamics.PorousMedia.gradient_hydraulicHead`: the gradient of the hydraulic head.
- `FluidDynamics.PorousMedia.darcyFlux_isotropic`: the isotropic Darcy flux in hydraulic-head form.
- `WantedExt.Physics.darcy_law_hydraulic_head`: dissipation of the Darcy flux, and its
  hydraulic-head form in an isotropic medium.

## iii. Table of contents

- A. The hydraulic head and the isotropic flux
- B. Darcy's law and the hydraulic head

## iv. References

- [A. Verruijt, *Soil Mechanics* (§6.2, eqs. (6.7)–(6.11), pp. 43–44)][verruijt2012soil].
-/

public section

open Matrix

namespace FluidDynamics.PorousMedia

/-! ## A. The hydraulic head and the isotropic flux -/

/-- The gradient of the hydraulic head. For real `ρ` and `g`, a function
`p : EuclideanSpace ℝ (Fin 3) → ℝ` differentiable at `x`, and `e_z = EuclideanSpace.single 2 1`,
the head `h y = p y / (ρ * g) + y 2` has gradient `(ρ * g)⁻¹ • ∇p x + e_z` at `x`. No condition
on `ρ` or `g` is needed: when `ρ * g = 0`, Lean's convention `p y / 0 = 0` makes `h y = y 2`, and
both sides are `e_z`.

Source: [A. Verruijt, *Soil Mechanics* (§6.2, eqs. (6.8)–(6.9), p. 43)][verruijt2012soil], for a
constant volumetric weight, which Verruijt writes `γw` for `ρ * g`. The case `ρ * g = 0` is
derived here. -/
lemma gradient_hydraulicHead {ρ g : ℝ} {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hp : DifferentiableAt ℝ p x) :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) => p y / (ρ * g) + y 2) x =
      (ρ * g)⁻¹ • gradient p x + EuclideanSpace.single 2 1 := by
  simp_rw [div_eq_inv_mul]
  exact ((hp.hasGradientAt.const_mul _).add (hasGradientAt_coord 2 x)).gradient

/-- Darcy's law in an isotropic medium, in hydraulic-head form. For real `ρ`, `μ`, `g` and `k`
with `ρ * g ≠ 0`, a function `p : EuclideanSpace ℝ (Fin 3) → ℝ` differentiable at `x`, and
`e_z = EuclideanSpace.single 2 1`, the Darcy flux `-(1 / μ) • (k • 1) (∇p x + (ρ * g) • e_z)` of
the isotropic permeability matrix `k • 1`, acting through `toEuclideanLin`, equals
`-(k * ρ * g / μ) • ∇h x` for the hydraulic head `h y = p y / (ρ * g) + y 2`. No sign condition on
`k` or `μ` is needed: when `μ = 0`, Lean's convention `1 / 0 = 0` makes both sides `0`.

Source: [A. Verruijt, *Soil Mechanics* (§6.2, eqs. (6.7)–(6.11), pp. 43–44)][verruijt2012soil],
for a positive intrinsic permeability and viscosity, where Verruijt writes `κ` for `k`, `γw` for
`ρ * g`, and `k` for the hydraulic conductivity `k * ρ * g / μ`. The cases of any real `k` and `μ`
are derived here. -/
lemma darcyFlux_isotropic {ρ μ g k : ℝ} (hρg : ρ * g ≠ 0) {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hp : DifferentiableAt ℝ p x) :
    -(1 / μ) • toEuclideanLin (k • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (gradient p x + (ρ * g) • EuclideanSpace.single 2 1) =
      -(k * ρ * g / μ) • gradient (fun y => p y / (ρ * g) + y 2) x := by
  rw [gradient_hydraulicHead hp]
  simp only [map_smul, LinearMap.smul_apply, toLpLin_one, LinearMap.id_apply]
  have hρ : ρ ≠ 0 := left_ne_zero_of_mul hρg
  have hg : g ≠ 0 := right_ne_zero_of_mul hρg
  rcases eq_or_ne μ 0 with hμ | hμ
  · simp [hμ]
  · match_scalars <;> field_simp

end FluidDynamics.PorousMedia

namespace WantedExt.Physics

/-! ## B. Darcy's law and the hydraulic head -/

/-- Let a fluid of constant density `ρ > 0` and viscosity `μ > 0` flow through a porous medium with
constant symmetric positive semidefinite intrinsic permeability matrix `K`, under gravity `-g • e_z`
with `g > 0`, in `ℝ³` with the Euclidean structure and `e_z` the third unit vector. For a
differentiable pressure field `p`, the Darcy flux is
`q x = -(1 / μ) • K (∇p x + (ρ * g) • e_z)`, with `K` acting as the linear map `toEuclideanLin K`.
Then:

1. `q` dissipates: `⟪q x, ∇p x + (ρ * g) • e_z⟫ ≤ 0` at every point `x`;
2. for an isotropic medium `K = k • 1` with `k > 0`, the hydraulic head `h x = p x / (ρ * g) + x 2`,
   in the same length unit, gives `q x = -K_h • ∇h x` at every point, with hydraulic conductivity
   `K_h = k * ρ * g / μ`.

The transmissivity `T = K_h * b` of a homogeneous confined layer of thickness `b > 0` and the pore
velocity `φ⁻¹ • q`, defined for porosity `φ > 0`, are definitions and are not stated. Deriving
Darcy's law from pore-scale flow is outside this statement.

Sources: A. Verruijt, *Soil Mechanics*, Delft University of Technology (2001), Chapter 6,
Section 6.2, Eqs. (6.7)–(6.11), pp. 41–42, for the isotropic law with gravity and the head form
`q = -K_h • ∇h`, where Verruijt writes `k` for the hydraulic conductivity `K_h`; K.-A. Lie,
*An Introduction to Reservoir Simulation Using MATLAB/GNU Octave*, Cambridge University Press
(2019), Section 2.4, p. 37, which says that a permeability tensor must be symmetric (Onsager) and
positive definite so that the flow component along the pressure drop has the sign of the drop. The
semidefinite generalization and the dissipation inequality, item 1, are the page's own consequence
of that sign condition and are not stated in either book. -/
theorem darcy_law_hydraulic_head {ρ μ g : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hg : 0 < g)
    (K : Matrix (Fin 3) (Fin 3) ℝ) (hK : K.PosSemidef) (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hp : Differentiable ℝ p) :
    let ez : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      -(1 / μ) • toEuclideanLin K (gradient p x + (ρ * g) • ez)
    (∀ x, inner ℝ (q x) (gradient p x + (ρ * g) • ez) ≤ 0) ∧
    ∀ k : ℝ, 0 < k → K = k • 1 →
      ∀ x, q x = -(k * ρ * g / μ) • gradient (fun y => p y / (ρ * g) + y 2) x := by
  intro ez q
  refine ⟨fun x => ?_, fun k _hk hKk x => ?_⟩
  · have hform : 0 ≤ inner ℝ (toEuclideanLin K (gradient p x + (ρ * g) • ez))
        (gradient p x + (ρ * g) • ez) :=
      (isPositive_toEuclideanLin_iff.mpr hK).inner_nonneg_left _
    simp only [q, real_inner_smul_left, neg_mul, neg_nonpos]
    exact mul_nonneg (one_div_pos.mpr hμ).le hform
  · subst hKk
    exact FluidDynamics.PorousMedia.darcyFlux_isotropic (mul_pos hρ hg).ne' (hp x)

end WantedExt.Physics
