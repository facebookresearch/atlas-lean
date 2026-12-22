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

/-- **First-order attenuation of the outgoing acoustic mode.** Consider an ideal gas at rest
in `x > 0`, with pressure `p₀ > 0`, density `ρ₀ > 0` and specific heat capacities `0 < Cv < Cp`
at constant volume and pressure, respectively. Lamb's linear model has shear viscosity
`μ > 0` and thermal conductivity `k > 0`. It neglects bulk viscosity, radiation, body forces
and quadratic heating. Set `γ = Cp/Cv`, `c = √(γ p₀/ρ₀)`, `b = c/√γ`, `ν = μ/ρ₀` and
`χ = k/(ρ₀ Cv)`.

Drive the plane `x = 0` at angular frequency `ω > 0`. With the convention `exp(iωt + mx)`,
the outgoing lossless exponent is `m₀ = -iω/c`. Scale `ν` and `χ` by one real parameter `ε`.
For a complex correction `z`, substitute `m₀ + εz` into Lamb's dispersion equation. The residual
and its derivative with respect to `ε` both vanish at zero exactly when `z = -α`, where
`α = (ω²/c³) (2ν/3 + (1 - b²/c²) χ/2)` is positive.

For all real times `t` and positions `x > 0`, the first-order acoustic mode with exponent
`m₀ - α` has amplitude `exp(-αx)`. This formula excludes the separate thermal mode.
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
