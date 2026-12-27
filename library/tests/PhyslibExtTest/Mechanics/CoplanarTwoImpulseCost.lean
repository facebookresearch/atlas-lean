/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.CoplanarTwoImpulseCost

/-!
# The two impulses in spatial coordinates

## i. Overview

Check the physical cost in an arbitrary oriented frame. Its first two axes span the
plane of the coast, and its third axis fixes the positive sense of both circles.

## ii. Key results

For every admissible coast the cost is the sum of the two spatial impulse magnitudes,
with the coast velocity after the first burn and before the second.

## iii. Table of contents

- A. Spatial velocity differences

## iv. References

- `PhyslibExt.Mechanics.CoplanarTwoImpulseCost` and `PhyslibExt.Mechanics.OrbitalPorts`
-/

open scoped Matrix
open Units.EngineeringFrames (bodyToInertialVec bodyToInertialVec_dotProduct)
open ClassicalMechanics.HohmannOptimality
open OrbitalPorts

/-! ## A. Spatial velocity differences -/

example (p : ClassicalMechanics.HohmannOptimality.Units) (a : KeplerArc p.mu)
    (h₀ : (a.state a.t₀).radius = p.r₁) (h₁ : (a.state a.t₁).radius = p.r₂)
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    let h : IsPlanarKeplerArc p.mu a.t₀ a.t₁ a.x a.y a.vx a.vy :=
      ⟨p.mu_pos, a.time_order, a.radius_pos, a.dx, a.dy, a.dvx, a.dvy⟩
    let cost := h.twoImpulseCost p.outward h₀ h₁
    cost.val = (KeplerArc.endpoints p a h₀ h₁).cost ∧
      cost.val =
        impulseMagnitude
          (bodyToInertialVec Q ![-(Real.sqrt (p.mu / p.r₁) * a.y a.t₀ / p.r₁),
            Real.sqrt (p.mu / p.r₁) * a.x a.t₀ / p.r₁, 0])
          (bodyToInertialVec Q ![a.vx a.t₀, a.vy a.t₀, 0]) +
        impulseMagnitude
          (bodyToInertialVec Q ![a.vx a.t₁, a.vy a.t₁, 0])
          (bodyToInertialVec Q ![-(Real.sqrt (p.mu / p.r₂) * a.y a.t₁ / p.r₂),
            Real.sqrt (p.mu / p.r₂) * a.x a.t₁ / p.r₂, 0]) := by
  intro h cost
  refine ⟨rfl, ?_⟩
  have jump (u v : Fin 3 → ℝ) :
      impulseMagnitude (bodyToInertialVec Q u) (bodyToInertialVec Q v) = impulseMagnitude u v := by
    have hsub : bodyToInertialVec Q v - bodyToInertialVec Q u =
        bodyToInertialVec Q (v - u) := by
      simp only [bodyToInertialVec, Matrix.mulVec_sub]
    unfold impulseMagnitude speedSq
    rw [hsub, bodyToInertialVec_dotProduct]
  simpa only [jump] using cost.property
