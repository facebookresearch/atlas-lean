/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Normalized pendulum energy on the cylinder

The state of the pendulum records an angle and an angular velocity.

## i. Overview

Measure the angle from the downward vertical. Using `Real.Angle` identifies positions a whole
number of turns apart, so the energy depends only on the point of the phase cylinder.

## ii. Key results

* `normalizedEnergy` gives the energy at a phase point.
* `normalizedEnergyLevel` collects the phase points with a prescribed energy.
* `energy_eq_normalizedEnergy` converts Physlib's physical energy to normalized units.

## iii. Table of contents

* A. Energy and level sets
* B. Relation to physical energy

## iv. References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
  (§6.7, pp. 203–205, (6.43)–(6.45) and the discussion of (6.48))][teschl2012ode].

## A. Energy and level sets
-/

@[expose] public section

namespace ClassicalMechanics.SimplePendulum

/-- For the undriven, undamped pendulum $\ddot\theta = -\sin\theta$, a phase point $(q,v)$
consists of an angle $q = [\theta] \in \mathbb R/(2\pi\mathbb Z)$ and an angular velocity
$v = \dot\theta \in \mathbb R$. Taking the potential to be zero at the hanging position,
the normalized energy is $H(q,v) = v^2/2 + 1 - \cos\theta$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§6.7, pp. 203–204, (6.43)–(6.45) and the discussion of (6.48))][teschl2012ode]. -/
noncomputable def normalizedEnergy (p : Real.Angle × ℝ) : ℝ :=
  p.2 ^ 2 / 2 + (1 - p.1.cos)

/-- For $E \in \mathbb R$, the energy level $H^{-1}(E)$ of the normalized pendulum consists of
the phase points $([\theta],v)$ on the cylinder $(\mathbb R/(2\pi\mathbb Z)) \times \mathbb R$
such that $v^2/2 + 1 - \cos\theta = E$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§6.7, (6.43)–(6.45) on p. 203, (6.48) on p. 204 and level sets on p. 205)][teschl2012ode]. -/
def normalizedEnergyLevel (E : ℝ) : Set (Real.Angle × ℝ) :=
  {p | normalizedEnergy p = E}

/-! ## B. Relation to physical energy -/

/-- Let $m,\ell,g > 0$ be the mass, length and gravitational acceleration of a simple pendulum.
For any real angle trajectory $\theta$ and time $t$, let $u$ be the angular velocity at $t$,
with the derivative taken as zero where the trajectory is not differentiable.
With $\omega = \sqrt{g/\ell}$, the physical energy at $t$ is
$mg\ell\,H([\theta(t)],u/\omega)$, where $H$ is the normalized energy on the cylinder.

Source: derived here from Physlib's definition of `SimplePendulum.energy` using
`SimplePendulum.ω_sq_mul_inertia`. -/
lemma energy_eq_normalizedEnergy (S : SimplePendulum) (θ : Time → EuclideanSpace ℝ (Fin 1))
    (t : Time) :
    S.energy θ t = S.m * S.g * S.ℓ *
      normalizedEnergy ((θ t 0 : Real.Angle), Time.deriv θ t 0 / S.ω) := by
  simp only [energy, kineticEnergy, potentialEnergy, normalizedEnergy, Real.Angle.cos_coe,
    PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, ← S.ω_sq_mul_inertia]
  field_simp [S.ω_ne_zero]

end ClassicalMechanics.SimplePendulum
