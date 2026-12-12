/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AsymptoticStructure.Common

/-! # The Falco–Gorenstein–Shapiro mass-sheet degeneracy -/

open Set Matrix
open scoped ContDiff

namespace WantedExt.Physics.GravitationalLensing

@[expose] public section

/-- The mass-sheet transformed lens potential
`ψ_λ(θ) = λ ψ(θ) + (1 - λ) |θ|² / 2`. If `ψ` is `C²` with convergence `κ`, its convergence is
`κ_λ = λ κ + (1 - λ)`. -/
noncomputable def glMassSheet (lam : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lam * ψ θ + (1 - lam) * ‖θ‖ ^ 2 / 2

/-- The time delay between images `θᵢ` and `θⱼ` of a source `β`:
`Δtᵢⱼ = (D_Δt / c) [T_β(θᵢ) - T_β(θⱼ)]` with time-delay distance `D_Δt = c D̂ / H₀`, where the
dimensionless factor `D̂ = H₀ (1 + z_d) D_d D_s / (c D_ds)` depends only on the redshifts and the
dimensionless cosmological parameters; hence `Δtᵢⱼ = (D̂ / H₀) [T_β(θᵢ) - T_β(θⱼ)]`. -/
noncomputable def glTimeDelay (Dhat H₀ : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (β θi θj : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Dhat / H₀ * (glFermatPotential ψ β θi - glFermatPotential ψ β θj)

end

/-- **Mass-sheet degeneracy (Falco–Gorenstein–Shapiro).** Let `ψ : ℝ² → ℝ` be a `C²` lens
potential with convergence `κ = ∇²ψ/2` (`glConvergence`), shear `(γ₁, γ₂)`, Jacobian
`A = I - Hess ψ` (`glLensJacobian`), magnification `μ = 1/det A` and Fermat potential
`φ(θ; β) = |θ - β|²/2 - ψ(θ)`. For `λ ≠ 0` let `ψ_λ = λ ψ + (1 - λ)|θ|²/2` (`glMassSheet`),
`κ_λ = λκ + (1 - λ)`, `β_λ = λβ`. Then:

1. `θ` solves the lens equation for `(ψ, β)` iff it solves it for `(ψ_λ, β_λ)`;
2. `κ_λ = λκ + (1 - λ)`, `γ_λ = λγ`, `A_λ = λA`, `μ_λ = μ/λ²`; where the denominators are nonzero,
   magnification ratios between images and the reduced shear `γ/(1 - κ)` (image shapes) are
   unchanged (elsewhere Lean's division by zero makes both sides `0`);
3. `φ_λ(θ; β_λ) = λ φ(θ; β) + ((λ² - λ)/2)|β|²`;
4. time delays (`glTimeDelay`, with `D_Δt ∝ c/H₀`) are reproduced by `ψ_λ` with `H₀` replaced by
   `λ H₀`; and requiring `κ_λ ≥ 0` everywhere bounds `λ (1 - κ) ≤ 1` at every point, which bounds
   `λ`, and for fixed `H₀ > 0` also the inferred Hubble constant `λ H₀`, from above when `κ < 1` at
   some point (`κ ≡ 1` gives no bound).

Sources: E. E. Falco, M. V. Gorenstein, I. I. Shapiro, "On model-dependent bounds on H₀ from
gravitational images: application to Q0957+561 A,B", Astrophys. J. 289 (1985), L1–L4;
P. Schneider, J. Ehlers, E. E. Falco, *Gravitational Lenses* (Springer, 1992). -/
public theorem_wanted massSheet_degeneracy (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (lam : ℝ) (hlam : lam ≠ 0) :
    let ψl := glMassSheet lam ψ
    -- 1. image positions
    (∀ β θ : EuclideanSpace ℝ (Fin 2), glLensMap ψ θ = β ↔ glLensMap ψl θ = lam • β) ∧
    -- 2. convergence, shear, Jacobian, magnifications, reduced shear
    (∀ θ : EuclideanSpace ℝ (Fin 2),
      glConvergence ψl θ = lam * glConvergence ψ θ + (1 - lam) ∧
      glShear1 ψl θ = lam * glShear1 ψ θ ∧ glShear2 ψl θ = lam * glShear2 ψ θ ∧
      glLensJacobian ψl θ = lam • glLensJacobian ψ θ ∧
      glMagnification ψl θ = glMagnification ψ θ / lam ^ 2 ∧
      glShear1 ψl θ / (1 - glConvergence ψl θ) = glShear1 ψ θ / (1 - glConvergence ψ θ) ∧
      glShear2 ψl θ / (1 - glConvergence ψl θ) = glShear2 ψ θ / (1 - glConvergence ψ θ)) ∧
    (∀ θ θ' : EuclideanSpace ℝ (Fin 2),
      glMagnification ψl θ / glMagnification ψl θ' =
        glMagnification ψ θ / glMagnification ψ θ') ∧
    -- 3. Fermat potential
    (∀ β θ : EuclideanSpace ℝ (Fin 2),
      glFermatPotential ψl (lam • β) θ =
        lam * glFermatPotential ψ β θ + (lam ^ 2 - lam) / 2 * ‖β‖ ^ 2) ∧
    -- 4. time delays and the Hubble constant; positivity bound
    (∀ (Dhat H₀ : ℝ) (β θi θj : EuclideanSpace ℝ (Fin 2)), H₀ ≠ 0 →
      glTimeDelay Dhat (lam * H₀) ψl (lam • β) θi θj = glTimeDelay Dhat H₀ ψ β θi θj) ∧
    ((∀ θ, 0 ≤ glConvergence ψl θ) → ∀ θ, lam * (1 - glConvergence ψ θ) ≤ 1)

end WantedExt.Physics.GravitationalLensing
