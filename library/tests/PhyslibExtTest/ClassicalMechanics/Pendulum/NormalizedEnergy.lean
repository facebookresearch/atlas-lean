/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.Pendulum.NormalizedEnergy
import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Geometric.Basic
import Mathlib.Tactic.NormNum

/-!
# Checks for normalized pendulum energy

The hanging and inverted rest states have different energies. At the hanging angle, speed
two gives the same energy as the inverted rest state.
-/

open ClassicalMechanics.SimplePendulum

example (q : ConfigurationSpace) (v : ℝ) :
    normalizedEnergy (q.angle, v) = v ^ 2 / 2 + (1 - q.cos) :=
  rfl

example (θ v E : ℝ) :
    ((θ : Real.Angle), v) ∈ normalizedEnergyLevel E ↔
      v ^ 2 / 2 + (1 - Real.cos θ) = E :=
  Iff.rfl

example (θ v : ℝ) (n : ℤ) :
    normalizedEnergy (↑(θ + n * (2 * Real.pi)), v) = normalizedEnergy (↑θ, v) := by
  simp only [normalizedEnergy, Real.Angle.cos_coe, Real.cos_add_int_mul_two_pi]

example : (0, 0) ∈ normalizedEnergyLevel 0 := by
  norm_num [normalizedEnergyLevel, normalizedEnergy]

example : ((Real.pi : Real.Angle), 0) ∈ normalizedEnergyLevel 2 := by
  norm_num [normalizedEnergyLevel, normalizedEnergy]

example : (0, -2) ∈ normalizedEnergyLevel 2 := by
  norm_num [normalizedEnergyLevel, normalizedEnergy]

-- Unit mass and length with gravity four give frequency two and energy scale four.
example (θ : Time → EuclideanSpace ℝ (Fin 1)) (t : Time) :
    (⟨1, 1, 4, by norm_num, by norm_num, by norm_num⟩ :
      ClassicalMechanics.SimplePendulum).energy θ t =
      4 * normalizedEnergy ((θ t 0 : Real.Angle), Time.deriv θ t 0 / 2) := by
  have h : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [energy_eq_normalizedEnergy]
  norm_num [ω, h]
