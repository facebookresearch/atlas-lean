/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import MathlibExt.Analysis.InnerProductSpace.EuclideanCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import PhyslibExt.EarthScience.RotatingFrameAcceleration

/-!
# Centrifugal potential in rotating Euler flow

In axes that rotate at a constant rate, the centrifugal acceleration is a gradient, so it can be
absorbed into the potential of gravity in the momentum balance of an inviscid fluid.

## i. Overview

A field is a function of a position in `EuclideanSpace ℝ (Fin 3)` and a time in `ℝ`. Positions and
vectors have Cartesian components in axes that rotate about the origin with constant angular
velocity `Ω`. The cross product is `EuclideanSpace.cross`, and `∇` is Mathlib's `gradient`, taken
in the position. The material derivative `D_t w = ∂_t w + (u · ∇) w` of a vector field `w` along
the relative velocity `u` is written at `(x, t)` as
`deriv (fun s => w x s) t + fderiv ℝ (fun y => w y t) x (u x t)`.

The inertial acceleration is a given field, and two laws for it are hypotheses of the theorem:
Euler's momentum law, and the frame transport law that expresses it by the material derivative of
the inertial velocity `u + Ω × x`.

## ii. Key results

- `EarthScience.rotating_euler_centrifugal_potential`: the centrifugal acceleration
  `-Ω × (Ω × x)` is the gradient of `‖Ω × x‖² / 2`, and the momentum balance in the rotating axes
  holds in two forms: with this acceleration as a term of its own, and with the geopotential
  `Ψ - ‖Ω × x‖² / 2`.

## iii. Table of contents

- A. The gradient of the centrifugal term
- B. The momentum balance in rotating axes

## iv. References

- [G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics* (§§2.1.1–2.1.4 and §2.2.1, in the
  numbering of the author's sample)][vallis2017atmospheric]
- [D. Tong, *Fluid Mechanics* (§4.3, pp. 126–127)][tong2026fluids] (not read; unverified)
-/

public section

namespace EarthScience

open Function (uncurry)
open EuclideanSpace (cross)
open scoped Gradient RealInnerProductSpace

/-!
## A. The gradient of the centrifugal term
-/

/-- The function `y ↦ ‖Ω × y‖² / 2` has the gradient `-Ω × (Ω × x)` at `x`. -/
private lemma hasGradientAt_norm_cross_sq_div_two (Ω x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun y => ‖cross Ω y‖ ^ 2 / 2) (-cross Ω (cross Ω x)) x := by
  have h := ((cross Ω).toContinuousLinearMap.hasFDerivAt (x := x)).norm_sq.mul_const (2⁻¹ : ℝ)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  have hperm : ⟪cross Ω x, cross Ω y⟫ = ⟪-cross Ω (cross Ω x), y⟫ := by
    rw [EuclideanSpace.inner_cross_permutation, EuclideanSpace.inner_cross_permutation,
      EuclideanSpace.cross_anticomm, real_inner_comm]
  simp [hperm]

/-!
## B. The momentum balance in rotating axes
-/

/-- **Centrifugal potential in rotating Euler flow.** Let `V ⊆ ℝ³` and `I ⊆ ℝ` be open. Describe
an inviscid fluid on `V × I` in Cartesian axes that rotate about the origin with constant angular
velocity `Ω`: let `u` be its velocity relative to these axes, `p` its pressure, `ρ > 0` its density
and `Ψ` the gravitational potential per unit mass, all of class `C¹` on `V × I`. For a vector field
`w`, write `D_t w = ∂_t w + (u · ∇) w`. Suppose that on `V × I` the inertial acceleration `aI`,
expressed in the rotating axes, satisfies

* Euler's momentum law `aI = -ρ⁻¹ ∇p - ∇Ψ`, and
* the frame transport law `aI = D_t v + Ω × v` for the inertial velocity `v = u + Ω × x`.

Then the centrifugal acceleration is a gradient: at every `x ∈ ℝ³`, the function
`y ↦ ‖Ω × y‖² / 2` has the gradient `-Ω × (Ω × x)`. With the geopotential `Φ = Ψ - ‖Ω × x‖² / 2`,
the momentum law becomes, on `V × I`,

`D_t u + 2 Ω × u = -ρ⁻¹ ∇p - ∇Ψ - Ω × (Ω × x) = -ρ⁻¹ ∇p - ∇Φ`.

Both laws are assumed, not derived. The fields are functions on `ℝ³ × ℝ`, of which only the values
on `V × I` matter. The proof does not use that `p` and `ρ` are of class `C¹` or that `ρ` is
positive; these hypotheses belong to the setting, and with them `∇p` and `ρ⁻¹` have their usual
meaning.

Source: [G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics* (§§2.1.1–2.1.4, pp. 12–14,
(2.5)–(2.16) and the text below (2.18), and §2.2.1, p. 15, (2.23)–(2.24), in the numbering of the
author's sample)][vallis2017atmospheric];
[D. Tong, *Fluid Mechanics* (§4.3, pp. 126–127, (4.28) and the following
paragraph)][tong2026fluids] (not read; unverified). -/
theorem rotating_euler_centrifugal_potential {V : Set (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
    (hV : IsOpen V) (hI : IsOpen I) (Ω : EuclideanSpace ℝ (Fin 3))
    {u aI : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p ρ Ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (uncurry u) (V ×ˢ I)) (_hp : ContDiffOn ℝ 1 (uncurry p) (V ×ˢ I))
    (_hρ : ContDiffOn ℝ 1 (uncurry ρ) (V ×ˢ I)) (hΨ : ContDiffOn ℝ 1 (uncurry Ψ) (V ×ˢ I))
    (_hρ_pos : ∀ x ∈ V, ∀ t ∈ I, 0 < ρ x t)
    (hEuler : ∀ x ∈ V, ∀ t ∈ I,
      aI x t = -(ρ x t)⁻¹ • ∇ (fun y => p y t) x - ∇ (fun y => Ψ y t) x)
    (htransport : ∀ x ∈ V, ∀ t ∈ I,
      aI x t = deriv (fun s => u x s + cross Ω x) t +
        fderiv ℝ (fun y => u y t + cross Ω y) x (u x t) + cross Ω (u x t + cross Ω x)) :
    (∀ x, HasGradientAt (fun y => ‖cross Ω y‖ ^ 2 / 2) (-cross Ω (cross Ω x)) x) ∧
      ∀ x ∈ V, ∀ t ∈ I,
        deriv (fun s => u x s) t + fderiv ℝ (fun y => u y t) x (u x t) + 2 • cross Ω (u x t) =
            -(ρ x t)⁻¹ • ∇ (fun y => p y t) x - ∇ (fun y => Ψ y t) x - cross Ω (cross Ω x) ∧
          deriv (fun s => u x s) t + fderiv ℝ (fun y => u y t) x (u x t) + 2 • cross Ω (u x t) =
            -(ρ x t)⁻¹ • ∇ (fun y => p y t) x - ∇ (fun y => Ψ y t - ‖cross Ω y‖ ^ 2 / 2) x := by
  have hcent := hasGradientAt_norm_cross_sq_div_two Ω
  refine ⟨hcent, fun x hx t ht => ?_⟩
  have hmem : V ×ˢ I ∈ nhds (x, t) := (hV.prod hI).mem_nhds ⟨hx, ht⟩
  have hslice : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (y, t)) x :=
    differentiableAt_id.prodMk (differentiableAt_const t)
  have hux : DifferentiableAt ℝ (fun y => u y t) x :=
    DifferentiableAt.comp (g := uncurry u) x
      ((hu.contDiffAt hmem).differentiableAt one_ne_zero) hslice
  have hΨx : DifferentiableAt ℝ (fun y => Ψ y t) x :=
    DifferentiableAt.comp (g := uncurry Ψ) x
      ((hΨ.contDiffAt hmem).differentiableAt one_ne_zero) hslice
  -- The transport law splits `aI` into relative, Coriolis and centripetal accelerations.
  have hconv : fderiv ℝ (fun y => u y t + cross Ω y) x (u x t) =
      fderiv ℝ (fun y => u y t) x (u x t) + cross Ω (u x t) :=
    congrArg (· (u x t))
      (hux.hasFDerivAt.add (cross Ω).toContinuousLinearMap.hasFDerivAt).fderiv
  have hsplit : aI x t = deriv (fun s => u x s) t + fderiv ℝ (fun y => u y t) x (u x t) +
      2 • cross Ω (u x t) + cross Ω (cross Ω x) := by
    rw [htransport x hx t ht, deriv_add_const, hconv, ← add_assoc]
    exact congrArg (WithLp.toLp 2) (rotating_acceleration_decomposition Ω (u x t) _ x)
  have hbalance : deriv (fun s => u x s) t + fderiv ℝ (fun y => u y t) x (u x t) +
      2 • cross Ω (u x t) =
        -(ρ x t)⁻¹ • ∇ (fun y => p y t) x - ∇ (fun y => Ψ y t) x - cross Ω (cross Ω x) := by
    rw [eq_sub_iff_add_eq, ← hsplit, hEuler x hx t ht]
  -- The gradient of the geopotential contains the centripetal part.
  have hgeo : ∇ (fun y => Ψ y t - ‖cross Ω y‖ ^ 2 / 2) x =
      ∇ (fun y => Ψ y t) x + cross Ω (cross Ω x) := by
    have h := hΨx.hasGradientAt.hasFDerivAt.sub (hcent x).hasFDerivAt
    rw [← map_sub, sub_neg_eq_add] at h
    exact HasGradientAt.gradient h
  exact ⟨hbalance, by rw [hbalance, hgeo, sub_add_eq_sub_sub]⟩

end EarthScience
