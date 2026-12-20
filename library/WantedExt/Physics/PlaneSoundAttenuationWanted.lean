/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt

/-! # Spatial attenuation of plane sound in a gas -/

namespace WantedExt.Physics

/-- **First-order attenuation of the outgoing acoustic mode.** In Lamb's linear model for an
ideal gas at rest, shear viscosity and heat conduction act without bulk viscosity, radiation,
body forces or quadratic heating. The acoustic mode driven at angular frequency `ω` at `x = 0`
has lossless exponent `m₀ = -iω/c` for the convention `exp(iωt + mx)`.

Scale the kinematic viscosity `ν` and thermal diffusivity `χ` by the same real parameter `ε`.
Substitution of `m₀ + εz` into the dispersion equation makes both the constant and the linear
terms vanish exactly when `z = -α`. The positive coefficient `α` gives the amplitude decay
of this first-order acoustic approximation in `x > 0`. The separate thermal mode is excluded.
Here `ω`, `χ` and `α` correspond to Lamb's `σ`, `ν′` and `1/l`.

Source: [H. Lamb, *Hydrodynamics* (6th ed., Art. 360, pp. 648–650,
equations (18)–(35))][lamb1945hydrodynamics]. -/
theorem_wanted planeSound_attenuation
    (p₀ ρ₀ Cv Cp μ k ω : ℝ) (hp : 0 < p₀) (hρ : 0 < ρ₀) (hv : 0 < Cv) (hC : Cv < Cp)
    (hμ : 0 < μ) (hk : 0 < k) (hω : 0 < ω) :
    let γ : ℝ := Cp / Cv
    let c : ℝ := Real.sqrt (γ * p₀ / ρ₀)
    let b : ℝ := c / Real.sqrt γ
    let ν : ℝ := μ / ρ₀
    let χ : ℝ := k / (ρ₀ * Cv)
    let m₀ : ℂ := -Complex.I * ω / c
    let α : ℝ := ω ^ 2 / c ^ 3 * (2 * ν / 3 + (1 - b ^ 2 / c ^ 2) * χ / 2)
    let residual (z : ℂ) (ε : ℝ) : ℂ :=
      let m := m₀ + (ε : ℂ) * z
      let v : ℂ := ↑(ε * ν)
      let d : ℂ := ↑(ε * χ)
      (ω : ℂ) ^ 3 + ((c : ℂ) ^ 2 * ω + Complex.I * (ω : ℂ) ^ 2 * (4 * v / 3 + d)) * m ^ 2 +
        d * (Complex.I * (b : ℂ) ^ 2 - 4 * v * ω / 3) * m ^ 4
    0 < α ∧
      (∀ z : ℂ, (residual z 0 = 0 ∧ HasDerivAt (residual z) 0 (0 : ℝ)) ↔ z = -(α : ℂ)) ∧
      ∀ t x : ℝ, 0 < x → ‖Complex.exp (Complex.I * ω * t + (m₀ - α) * x)‖ = Real.exp (-α * x)

end WantedExt.Physics
