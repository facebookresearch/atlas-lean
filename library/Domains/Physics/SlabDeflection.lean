/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Equations of motion for two charge-deflection experiments

The electric field is specified in space, with no prescribed crossing time. The magnetic run
has a constant field and an arbitrary initial direction perpendicular to it. Both runs start
at time zero. Coordinates in `Fin 3 → ℝ` are numbered from zero; lengths are Euclidean.
-/

open Set Matrix Real

namespace ChargeDeflection

/-- Motion of a charge `q` of mass `m` from the origin with initial velocity `v e₁`.
On nonnegative times `u` is the velocity of `x`, with a right derivative for `x` at entry.
Newton's law is in impulse form: the change in momentum from entry to time `t` is the
integral of the force `q E e₂` where `0 ≤ x₁ ≤ ℓ`, zero elsewhere. This formulation permits
jumps in acceleration at the faces of the slab. -/
public structure IsElectricSlabMotion (q m v ℓ E : ℝ) (x u : ℝ → Fin 3 → ℝ) : Prop where
  /-- Position at entry. -/
  entry : x 0 = 0
  /-- Velocity at entry. -/
  incident : u 0 = ![v, 0, 0]
  /-- The time derivative of position on the forward half-line. -/
  velocity : ∀ t ∈ Ici 0, HasDerivWithinAt x (u t) (Ici 0) t
  /-- Momentum balance for the position-dependent transverse force. -/
  impulse : ∀ t ∈ Ici 0, m • (u t - u 0) =
    (∫ s in (0 : ℝ)..t, if x s 0 ∈ Icc 0 ℓ then q * E else 0) • ![0, 1, 0]

/-- Magnetic motion of a charge `q` of mass `m`, starting anywhere at speed `v` normal to a
constant field `b` of magnitude `B`. On nonnegative times the velocity `w` of `y` satisfies
`(m w)' = q (w × b)`, with no electric force. Derivatives at zero are from the right. -/
public structure IsTransverseMagneticMotion (q m v B : ℝ) (b : Fin 3 → ℝ)
    (y w : ℝ → Fin 3 → ℝ) : Prop where
  /-- Euclidean field strength. -/
  strength : √(b ⬝ᵥ b) = B
  /-- Euclidean speed at time zero. -/
  speed : √(w 0 ⬝ᵥ w 0) = v
  /-- Orthogonality of the initial velocity to the field. -/
  transverse : w 0 ⬝ᵥ b = 0
  /-- The time derivative of position on the forward half-line. -/
  velocity : ∀ t ∈ Ici 0, HasDerivWithinAt y (w t) (Ici 0) t
  /-- The derivative of momentum is the magnetic Lorentz force. -/
  lorentz : ∀ t ∈ Ici 0, HasDerivWithinAt (fun s => m • w s) (q • (w t ⨯₃ b)) (Ici 0) t

end ChargeDeflection
