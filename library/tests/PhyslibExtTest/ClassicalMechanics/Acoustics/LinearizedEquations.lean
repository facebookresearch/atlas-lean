/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum

import PhyslibExt.ClassicalMechanics.Acoustics.LinearizedEquations

/-!
# Linearized acoustics checks

Focused checks for `PhyslibExt.ClassicalMechanics.Acoustics.LinearizedEquations`: air at rest as a
`QuiescentFluid` with a real isentropic pressure–density relation; the divergence of the position
field; the wave equation with all fields zero; the plane wave `e^{2 i x₀}` along the first axis as a
solution of the source-free Helmholtz equation; the specific acoustic impedance of air; the
exclusion of zero velocity amplitude for the unit-amplitude, positive-frequency first-axis wave with
`k = ω / c₀`; and the time-averaged intensity of a plane wave of amplitude `2`.

## i. Overview

These are elaboration and non-vacuity checks, not new results.

## ii. Key results

- `PhyslibExtTest.ClassicalMechanics.Acoustics.LinearizedEquations.air`: air at rest, with
  `c₀ = √(γ p₀ / ρ₀)` from the pressure `p₀ (ρ / ρ₀) ^ γ`.

## iii. Table of contents

- A. Air at rest
- B. The operators and the wave equation
- C. Plane waves

## iv. References

- `PhyslibExt.ClassicalMechanics.Acoustics.LinearizedEquations`
-/

open Acoustics

local notation "Space3" => EuclideanSpace ℝ (Fin 3)

namespace PhyslibExtTest.ClassicalMechanics.Acoustics.LinearizedEquations

/-! ## A. Air at rest -/

/-- Air at rest: density `6 / 5`, pressure `101325`, with the isentropic relation
`p = p₀ (ρ / ρ₀) ^ (7 / 5)`, whose derivative at `ρ₀` is `(7 / 5) p₀ / ρ₀ = c₀ ^ 2`. -/
noncomputable def air : QuiescentFluid where
  ρ₀ := 6 / 5
  p₀ := 101325
  c₀ := Real.sqrt (7 / 5 * 101325 / (6 / 5))
  pressureOfDensity := fun ρ => 101325 * (ρ / (6 / 5)) ^ (7 / 5 : ℝ)
  ρ₀_pos := by norm_num
  p₀_pos := by norm_num
  c₀_pos := by positivity
  pressure_ρ₀ := by simp
  hasDerivAt_pressure := by
    have h1 : HasDerivAt (fun ρ : ℝ => ρ / (6 / 5)) (1 / (6 / 5)) (6 / 5) := by
      simpa using (hasDerivAt_id (6 / 5 : ℝ)).div_const (6 / 5)
    have h2 := (h1.rpow_const (p := (7 / 5 : ℝ)) (Or.inl (by norm_num))).const_mul 101325
    convert h2 using 1
    rw [Real.sq_sqrt (by positivity)]
    norm_num

/-- The air at rest has a positive specific acoustic impedance. -/
example : 0 < specificAcousticImpedance air.ρ₀ air.c₀ :=
  specificAcousticImpedance_pos air.ρ₀_pos air.c₀_pos

/-- The sound speed of the air is the square root of `γ p₀ / ρ₀` for `γ = 7 / 5`. -/
example : air.c₀ ^ 2 = 7 / 5 * 101325 / (6 / 5) := by
  show Real.sqrt (7 / 5 * 101325 / (6 / 5)) ^ 2 = _
  rw [Real.sq_sqrt (by positivity)]

/-! ## B. The operators and the wave equation -/

/-- The divergence of the position field is `3`. -/
example : divergence ℝ (fun x : Space3 => x) 0 = 3 := by
  simp [divergence]

/-- With every field zero the hypotheses of the wave equation hold and the conclusion is read
at an arbitrary position and time. -/
example (x : Space3) (t : ℝ) :
    DifferentiableAt ℝ (fun _ => (0 : ℝ)) t ∧ DifferentiableAt ℝ (fun _ => (0 : Space3)) x ∧
      (1 / air.c₀ ^ 2) * deriv (fun s => deriv (fun _ => (0 : ℝ)) s) t -
          Laplacian.laplacian (fun _ : Space3 => (0 : ℝ)) x =
        deriv (fun _ => (0 : ℝ)) t - divergence ℝ (fun _ => (0 : Space3)) x := by
  have h := wave_equation_of_linearized_acoustics air (Ω := Set.univ) isOpen_univ
    (ρ' := fun _ _ => 0) (p' := fun _ _ => 0) (u' := fun _ _ => 0)
    (qm := fun _ _ => 0) (fv := fun _ _ => 0)
    contDiffOn_const contDiffOn_const contDiffOn_const
    (by intro x _ t; simp) (by intro x _ t; simp)
    (by intro x _ t; simp) x (Set.mem_univ x) t
  exact h

/-! ## C. Plane waves -/

/-- The unit vector along the first axis. -/
noncomputable def e₀ : Space3 := EuclideanSpace.single 0 1

lemma norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

/-- The plane wave `e^{2 i x₀}` along the first axis solves `Δp + 4 p = 0`. -/
example (x : Space3) :
    Laplacian.laplacian (planeWave 1 2 e₀) x + ((2 : ℝ) : ℂ) ^ 2 * planeWave 1 2 e₀ x = 0 :=
  planeWave_helmholtz 1 2 norm_e₀ x

/-- For a frequency `ω > 0` and `k = ω / c₀`, a zero velocity amplitude does not satisfy the
source-free momentum equation for the plane wave of amplitude `1` along the first axis in the air:
the velocity of such a wave at the origin is
`p / (ρ₀ c₀) ≠ 0`. -/
example (ω : ℝ) (hω : 0 < ω) :
    ¬ ∀ x ∈ (Set.univ : Set Space3), ∀ t : ℝ, ∀ i : Fin 3,
      air.ρ₀ * deriv (fun s => (((fun _ _ => 0 : Space3 → Fin 3 → ℂ) x i) * phase ω s).re) t +
        gradient (fun y => (planeWave 1 (ω / air.c₀) e₀ y * phase ω t).re) x i = 0 := by
  intro h
  have := plane_wave_velocity air hω (Ω := Set.univ) 1 e₀ (fun _ _ => 0) h 0
    (Set.mem_univ _) 0
  have h0 : planeWave 1 (ω / air.c₀) e₀ 0 = 1 := by simp [planeWave]
  have hne : ((air.ρ₀ * air.c₀ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos air.ρ₀_pos air.c₀_pos).ne'
  have he : ((e₀ 0 : ℝ) : ℂ) = 1 := by simp [e₀]
  rw [h0, he, one_mul] at this
  exact (one_div_ne_zero hne) (by simpa using this.symm)

/-- The time-averaged intensity of the plane wave of amplitude `2` along the first axis in the air
has the first component `4 / (2 ρ₀ c₀)`. -/
example :
    periodAverage 1 (fun t =>
        (planeWave 2 (1 / air.c₀) e₀ 0 * phase 1 t).re *
          (((e₀ 0 : ℝ) : ℂ) * planeWave 2 (1 / air.c₀) e₀ 0 / ((air.ρ₀ * air.c₀ : ℝ) : ℂ) *
            phase 1 t).re) =
      4 / (2 * (air.ρ₀ * air.c₀)) := by
  have h := plane_wave_intensity air one_pos (pa := 2) (n := e₀) (x := 0)
    (û := fun i => (e₀ i : ℂ) * planeWave 2 (1 / air.c₀) e₀ 0 / ((air.ρ₀ * air.c₀ : ℝ) : ℂ))
    (fun i => by simp) 0
  rw [h]
  simp [e₀]
  norm_num

end PhyslibExtTest.ClassicalMechanics.Acoustics.LinearizedEquations
