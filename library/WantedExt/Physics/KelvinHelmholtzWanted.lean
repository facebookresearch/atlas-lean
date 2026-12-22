/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.RCLike.Sqrt

/-! # Kelvin–Helmholtz instability of a vortex sheet -/

open Filter Topology

namespace WantedExt.Physics

/-- Two inviscid fluid layers have densities `ρ₁, ρ₂ > 0` and horizontal velocities `U₁, U₂`.
Fluid 1 occupies `z > 0`, fluid 2 occupies `z < 0`, gravity is `-g e_z` with `g ≥ 0`, and the
flat interface carries surface tension `γ ≥ 0`. For two-dimensional irrotational disturbances,
`Mode k ω` means that a nonzero interface displacement and exponentially decaying complex
velocity potentials of the prescribed normal-mode form satisfy the harmonic equations and the
linearized kinematic and pressure conditions at `z = 0`.

1. For every `k > 0`, such a mode exists exactly when `ω` satisfies the dispersion relation
   `ρ₁ (ω - k U₁)² + ρ₂ (ω - k U₂)² = γ k³ + g k (ρ₂ - ρ₁)`.
2. Its roots are `(k (ρ₁ U₁ + ρ₂ U₂) ± sqrt (D k)) / (ρ₁ + ρ₂)`, where
   `D k = (ρ₁ + ρ₂) (γ k³ + g k (ρ₂ - ρ₁)) - ρ₁ ρ₂ k² (U₁ - U₂)²` is real and the square
   root in the frequency formula is complex. The roots may coincide. A growing mode exists
   exactly when `D k < 0`; its phase factor has norm `exp (ω.im * t)`.
3. If `g = γ = 0` and `U₁ ≠ U₂`, every `k > 0` has a growing mode with growth rate
   `sqrt (ρ₁ ρ₂) / (ρ₁ + ρ₂) * |U₁ - U₂| * k`.
4. If `g > 0`, `γ > 0` and `ρ₂ > ρ₁`, some `k > 0` has a growing mode exactly when
   `(U₁ - U₂)² > 2 (ρ₁ + ρ₂) / (ρ₁ ρ₂) * sqrt (γ g (ρ₂ - ρ₁))`.

Source: D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Sections 5.1–5.1.4,
Equations (5.2)–(5.11) and the threshold following (5.11), pp. 183–191,
https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf; also published as *Fluid Mechanics*,
Lectures on Theoretical Physics, Volume 4, Cambridge University Press. -/
public theorem_wanted kelvin_helmholtz_instability {ρ₁ ρ₂ U₁ U₂ g γ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hg : 0 ≤ g) (hγ : 0 ≤ γ) :
    let E : ℝ → ℂ → ℝ → ℝ → ℂ := fun k ω x t =>
      Complex.exp (Complex.I * ((k * x : ℝ) - ω * (t : ℂ)))
    let Mode : ℝ → ℂ → Prop := fun k ω =>
      ∃ η₀ A₁ A₂ : ℂ, η₀ ≠ 0 ∧
        let η : ℝ → ℝ → ℂ := fun x t => η₀ * E k ω x t
        let φ₁ : ℝ → ℝ → ℝ → ℂ := fun x z t =>
          A₁ * Complex.exp ((-k * z : ℝ) : ℂ) * E k ω x t
        let φ₂ : ℝ → ℝ → ℝ → ℂ := fun x z t =>
          A₂ * Complex.exp ((k * z : ℝ) : ℂ) * E k ω x t
        (∀ x z t : ℝ, 0 < z →
          deriv (deriv (fun y => φ₁ y z t)) x +
            deriv (deriv (fun y => φ₁ x y t)) z = 0) ∧
        (∀ x z t : ℝ, z < 0 →
          deriv (deriv (fun y => φ₂ y z t)) x +
            deriv (deriv (fun y => φ₂ x y t)) z = 0) ∧
        (∀ x t : ℝ, Tendsto (fun z => φ₁ x z t) atTop (𝓝 0)) ∧
        (∀ x t : ℝ, Tendsto (fun z => φ₂ x z t) atBot (𝓝 0)) ∧
        (∀ x t : ℝ, deriv (fun z => φ₁ x z t) 0 =
          deriv (η x) t + (U₁ : ℂ) * deriv (fun y => η y t) x) ∧
        (∀ x t : ℝ, deriv (fun z => φ₂ x z t) 0 =
          deriv (η x) t + (U₂ : ℂ) * deriv (fun y => η y t) x) ∧
        (∀ x t : ℝ,
          (ρ₁ : ℂ) * (deriv (φ₁ x 0) t + (U₁ : ℂ) * deriv (fun y => φ₁ y 0 t) x) -
            (ρ₂ : ℂ) * (deriv (φ₂ x 0) t + (U₂ : ℂ) * deriv (fun y => φ₂ y 0 t) x) +
            (g * (ρ₁ - ρ₂) : ℝ) * η x t =
              -(γ : ℂ) * deriv (deriv (fun y => η y t)) x)
    let Dispersion : ℝ → ℂ → Prop := fun k ω =>
      (ρ₁ : ℂ) * (ω - (k * U₁ : ℝ)) ^ 2 +
        (ρ₂ : ℂ) * (ω - (k * U₂ : ℝ)) ^ 2 =
          ((γ * k ^ 3 + g * k * (ρ₂ - ρ₁) : ℝ) : ℂ)
    let D : ℝ → ℝ := fun k =>
      (ρ₁ + ρ₂) * (γ * k ^ 3 + g * k * (ρ₂ - ρ₁)) -
        ρ₁ * ρ₂ * k ^ 2 * (U₁ - U₂) ^ 2
    (∀ (k : ℝ), 0 < k → ∀ ω : ℂ, Mode k ω ↔ Dispersion k ω) ∧
    (∀ (k : ℝ), 0 < k →
      (∀ ω : ℂ, Dispersion k ω ↔
        ω = (((k * (ρ₁ * U₁ + ρ₂ * U₂) : ℝ) : ℂ) + Complex.sqrt (D k : ℂ)) /
          ((ρ₁ + ρ₂ : ℝ) : ℂ) ∨
        ω = (((k * (ρ₁ * U₁ + ρ₂ * U₂) : ℝ) : ℂ) - Complex.sqrt (D k : ℂ)) /
          ((ρ₁ + ρ₂ : ℝ) : ℂ)) ∧
      ((∃ ω : ℂ, Mode k ω ∧ 0 < ω.im) ↔ D k < 0) ∧
      (∀ (ω : ℂ) (x t : ℝ), ‖E k ω x t‖ = Real.exp (ω.im * t))) ∧
    (g = 0 → γ = 0 → U₁ ≠ U₂ → ∀ (k : ℝ), 0 < k →
      ∃ ω : ℂ, Mode k ω ∧ 0 < ω.im ∧
        ω.im = Real.sqrt (ρ₁ * ρ₂) / (ρ₁ + ρ₂) * |U₁ - U₂| * k) ∧
    (0 < g → 0 < γ → ρ₁ < ρ₂ →
      ((∃ (k : ℝ) (ω : ℂ), 0 < k ∧ Mode k ω ∧ 0 < ω.im) ↔
        (U₁ - U₂) ^ 2 >
          2 * (ρ₁ + ρ₂) / (ρ₁ * ρ₂) * Real.sqrt (γ * g * (ρ₂ - ρ₁))))

end WantedExt.Physics
