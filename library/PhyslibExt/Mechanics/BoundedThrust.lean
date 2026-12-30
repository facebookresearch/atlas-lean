/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhyslibExt.Mechanics.SpaceTrajectoryModels
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Bounded thrust at constant exhaust speed

## i. Overview

The state equations specify the rates of change of position, velocity and mass at one
instant. The two controls at that instant are the thrust magnitude and its direction.

## ii. Key results

* `DynamicsAt.norm_acceleration_sub_gravity` gives the magnitude of the thrust acceleration.
* `dynamicsAt_burn_iff` identifies the controls for the collinear burn in zero gravity.

## iii. Table of contents

* A. State equations
* B. The prescribed burn

## iv. References

The credits for the equations appear on `DynamicsAt`. The burn histories are those of
`PhyslibExt.Mechanics.SpaceTrajectoryModels`.
-/

@[expose] public section

namespace PhyslibExt.Mechanics.BoundedThrust

open Set SpaceTrajectoryModels

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ## A. State equations -/

/-- Bounded-thrust dynamics at time `t` for position `r` and velocity `v` in Euclidean
three-space and mass `m`. The constant exhaust speed `c`, maximum thrust `Tmax` and current
mass `m t` are positive. The thrust magnitude `T` ranges from zero to `Tmax` inclusive.
The direction `u` has unit length even when `T = 0`.

The position derivative is the current velocity. The velocity derivative is gravity at
the current position plus an acceleration of magnitude `T / m t` along `u`. The mass
derivative is `-T / c`.

Source: [J. M. Longuski, J. J. Guzman and J. E. Prussing, *Optimal Control with Aerospace
Applications* (ch. 10, §10.2, p. 189, (10.1)–(10.2) and `T = bc` for mass flow rate `b`,
§10.4, pp. 191–192, (10.5), (10.10)–(10.13), §10.5.1, pp. 193–194, thrust bounds and
(10.29))][longuski2014optimal] (not read; unverified).

Source: [L. Mascolo and L. Casalino, *Optimal Escape from Sun-Earth and Earth-Moon L2 with
Electric Propulsion* (§2, p. 3, (3), mass equation)][mascolo2022escape] (not read; unverified).

Source: [J. J. Guzmán, L. M. Mailhe, C. Schiff, S. P. Hughes and D. C. Folta, *Primer Vector
Optimization: Survey of Theory, New Analysis and Applications* (pp. 2–3, (1)–(2), (8)–(9)
and (12a)–(13a))][guzman2002primer] (not read; unverified). -/
def DynamicsAt (g : ℝ³ → ℝ³) (c Tmax : ℝ) (r v : ℝ → ℝ³) (m : ℝ → ℝ) (t T : ℝ) (u : ℝ³) : Prop :=
  0 < c ∧ 0 < Tmax ∧ 0 < m t ∧ T ∈ Icc 0 Tmax ∧ ‖u‖ = 1 ∧
    HasDerivAt r (v t) t ∧ HasDerivAt v (g (r t) + (T / m t) • u) t ∧
    HasDerivAt m (-T / c) t

/-- Under the bounded-thrust equations, the Euclidean norm of the acceleration relative
to gravity equals the thrust magnitude divided by the current mass, including on a coast. -/
lemma DynamicsAt.norm_acceleration_sub_gravity {g : ℝ³ → ℝ³} {c Tmax : ℝ} {r v : ℝ → ℝ³}
    {m : ℝ → ℝ} {t T : ℝ} {u : ℝ³} (h : DynamicsAt g c Tmax r v m t T u) :
    ‖deriv v t - g (r t)‖ = T / m t := by
  obtain ⟨_, _, hm, hT, hu, _, hv, _⟩ := h
  rw [hv.deriv, add_sub_cancel_left, norm_smul, hu, mul_one,
    Real.norm_of_nonneg (div_nonneg hT.1 hm.le)]

/-! ## B. The prescribed burn -/

/-- On the closed burn interval `[0, 1]`, take the prescribed position and velocity
along `u` and the mass `burnMass`. In zero gravity with exhaust speed one, these histories
obey the equations with thrust `T` in direction `u` exactly when `u` has unit length,
`T = 1` and the thrust ceiling is at least one. -/
lemma dynamicsAt_burn_iff {t T Tmax : ℝ} {u : ℝ³} (ht : t ∈ Icc (0 : ℝ) 1) :
    DynamicsAt 0 1 Tmax (fun s => burnPosition s • u) (fun s => burnVelocity s • u)
      burnMass t T u ↔ ‖u‖ = 1 ∧ T = 1 ∧ 1 ≤ Tmax := by
  constructor
  · rintro ⟨_, _, _, hT, hu, _, _, hm⟩
    have h : T = 1 := by simpa using hm.unique (hasDerivAt_burnMass t)
    exact ⟨hu, h, h ▸ hT.2⟩
  · rintro ⟨hu, rfl, hmax⟩
    have h : t < 2 := ht.2.trans_lt one_lt_two
    refine ⟨one_pos, one_pos.trans_le hmax, burnMass_pos ht, ⟨zero_le_one, hmax⟩, hu,
      (hasDerivAt_burnPosition h).smul_const u, ?_, ?_⟩
    · simpa only [Pi.zero_apply, zero_add, burnMass] using
        (hasDerivAt_burnVelocity h).smul_const u
    · simpa only [div_one] using hasDerivAt_burnMass t

end PhyslibExt.Mechanics.BoundedThrust
