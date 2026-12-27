/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Energy and angular momentum of a binary system

Each body has a constant moment of inertia and a spin vector.

## i. Overview

A state records the two spins, a unit orbit normal, a positive semi-major axis and
a signed eccentricity of magnitude less than one. An equilibrium is stationary
along every admissible curve that keeps the angular momentum vector fixed.

## ii. Key results

- `tidalAngMom` and `tidalEnergy` include the orbital and both spin contributions.
- `IsTidalEquilibrium` uses the first variation at fixed total angular momentum.

## iii. Table of contents

- A. Binary states
- B. Orbital scales

## iv. References

- [P. Hut, *Stability of Tidal Equilibrium* (pp. 167–168, (2.1)–(2.7))][hut1980tidal]
  gives the momentum and energy formulas and stationary equations. Here critical
  points are defined by curves. Eccentricity enters the model through its square.
-/

open Matrix

namespace PhyslibExt.EarthScience.TidalEquilibrium

noncomputable section

/-! ## A. Binary states -/

/-- Binary state $(\omega_1, \omega_2, \hat h, a, e)$: spin vectors, unit orbit
normal, semi-major axis and (signed) eccentricity. -/
public abbrev TidalState := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ × ℝ

/-- States with $a > 0$, $e^2 < 1$ and $|\hat h| = 1$. -/
@[expose] public def TidalAdmissible (x : TidalState) : Prop :=
  0 < x.2.2.2.1 ∧ x.2.2.2.2 ^ 2 < 1 ∧ x.2.2.1 ⬝ᵥ x.2.2.1 = 1

/-- Total angular momentum of the binary.
$L = C_1\omega_1 + C_2\omega_2 + \mu_r\sqrt{GMa(1 - e^2)}\,\hat h$, where $M = m_1 + m_2$ and
$\mu_r = m_1 m_2/M$. -/
@[expose] public def tidalAngMom (G m₁ m₂ C₁ C₂ : ℝ) (x : TidalState) : Fin 3 → ℝ :=
  C₁ • x.1 + C₂ • x.2.1 +
    (m₁ * m₂ / (m₁ + m₂) * Real.sqrt (G * (m₁ + m₂) * x.2.2.2.1 * (1 - x.2.2.2.2 ^ 2))) •
      x.2.2.1

/-- Total energy of the binary. $E = C_1|\omega_1|^2/2 + C_2|\omega_2|^2/2 - Gm_1m_2/(2a)$. -/
@[expose] public def tidalEnergy (G m₁ m₂ C₁ C₂ : ℝ) (x : TidalState) : ℝ :=
  C₁ * (x.1 ⬝ᵥ x.1) / 2 + C₂ * (x.2.1 ⬝ᵥ x.2.1) / 2 - G * m₁ * m₂ / (2 * x.2.2.2.1)

/-- Tidal equilibrium. An admissible critical point of $E$ on its level set of $L$ (every
differentiable admissible curve through $x$ along which $L$ is constant has $dE/dt = 0$ at $x$). -/
@[expose] public def IsTidalEquilibrium (G m₁ m₂ C₁ C₂ : ℝ) (x : TidalState) : Prop :=
  TidalAdmissible x ∧
    ∀ γ : ℝ → TidalState, γ 0 = x → DifferentiableAt ℝ γ 0 → (∀ t, TidalAdmissible (γ t)) →
      (∀ t, tidalAngMom G m₁ m₂ C₁ C₂ (γ t) = tidalAngMom G m₁ m₂ C₁ C₂ x) →
      deriv (fun t => tidalEnergy G m₁ m₂ C₁ C₂ (γ t)) 0 = 0

/-! ## B. Orbital scales -/

/-- Orbital angular momentum constant. $h = \mu_r(GM)^{2/3}$, so that the circular orbital angular
momentum is $h\,n^{-1/3}$. -/
@[expose] public def tidalH (G m₁ m₂ : ℝ) : ℝ :=
  m₁ * m₂ / (m₁ + m₂) * (G * (m₁ + m₂)) ^ ((2 : ℝ) / 3)

/-- Mean motion. $n = \sqrt{GM/a^3}$. -/
@[expose] public def meanMotion (GM a : ℝ) : ℝ := Real.sqrt (GM / a ^ 3)

end

end PhyslibExt.EarthScience.TidalEquilibrium
