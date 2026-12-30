/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Exponential

/-! # Kirchhoff's elliptic vortex -/

open Complex Filter Topology

namespace WantedExt.Physics

/-- **Kirchhoff's elliptic vortex.** Let the semiaxes satisfy `a > b > 0` and let the signed
vorticity `ω` be nonzero. Take a liquid of constant density `ρ > 0` in the plane `ℂ`, with
conservative body force per unit mass `-∇Φ` for a potential `Φ` differentiable in space at
each time. There exist a jointly continuous velocity `u` and a spatially continuous pressure
`p`. At every time `u` tends to zero at spatial infinity.

The ellipse centred at the origin with semiaxes `a, b` turns at rate `n = abω/(a+b)²`.
Its principal coordinates are `x + iy = exp(-i n t) z`, so its boundary is `q = 1` for
`q = (x/a)² + (y/b)²`. Through every boundary point at every time there is a fluid trajectory
that stays on the moving boundary for all time.

Off the boundary, `u` has a time derivative and a spatial derivative `D`, and `p` is
spatially differentiable. The incompressible Euler equations hold there:
`∂ₜu + D(u) = -ρ⁻¹ ∇p - ∇Φ` and `tr D = 0`. The planar curl `∂₁u₂ - ∂₂u₁` is `ω` inside
and zero outside. In the interior, the inertial velocity resolved along the principal axes
is `i ∇ψ = (-ψ_y, ψ_x)` for the stream function `ψ(x,y) = (ω/2) (b x²/(a+b) + a y²/(a+b))`.

Source: [H. Lamb, *Hydrodynamics* (6th ed., Ch. VII, Art. 146, opening and (1),
pp. 203–204; Art. 154, (3)–(7), p. 219;
Art. 159, (1)–(10), p. 232)][lamb1932hydrodynamics] (not read; unverified). -/
public theorem_wanted kirchhoff_elliptic_vortex (a b ω ρ : ℝ) (hab : b < a) (hb : 0 < b)
    (hω : ω ≠ 0) (hρ : 0 < ρ) (Φ : ℝ → ℂ → ℝ) (hΦ : ∀ t, Differentiable ℝ (Φ t)) :
    let n := a * b / (a + b) ^ 2 * ω
    let axes (t : ℝ) (z : ℂ) := Complex.exp (-I * (n * t : ℝ)) * z
    let q (t : ℝ) (z : ℂ) := ((axes t z).re / a) ^ 2 + ((axes t z).im / b) ^ 2
    let ψ (w : ℂ) := ω / 2 * (b / (a + b) * w.re ^ 2 + a / (a + b) * w.im ^ 2)
    ∃ (u : ℝ → ℂ → ℂ) (p : ℝ → ℂ → ℝ), Continuous (Function.uncurry u) ∧
      ∀ t, Continuous (p t) ∧ Tendsto (u t) (cocompact ℂ) (𝓝 0) ∧
        ∀ z, (q t z = 1 → ∃ γ : ℝ → ℂ, γ t = z ∧
          ∀ s, HasDerivAt γ (u s (γ s)) s ∧ q s (γ s) = 1) ∧
          (q t z ≠ 1 →
            let D := fderiv ℝ (u t) z
            DifferentiableAt ℝ (u t) z ∧ DifferentiableAt ℝ (p t) z ∧
            HasDerivAt (fun s => u s z)
              (-(ρ⁻¹ • gradient (p t) z) - gradient (Φ t) z - D (u t z)) t ∧
            (D 1).re + (D I).im = 0 ∧
            (D 1).im - (D I).re = (if q t z < 1 then ω else 0) ∧
            (q t z < 1 → axes t (u t z) = I * gradient ψ (axes t z)))

end WantedExt.Physics
