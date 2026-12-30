/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.LtiTransferIdentifiabilityTransferDegreeBounds
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Linear reaction–advection–diffusion models with one observed field

The differential-algebra model is local on a spatial interval. Its data at a point are jets:
tables of derivative values, without factorials. The initial spatial derivatives are free;
there is no observation of the hidden initial profiles or of boundary fluxes. This formalism
does not ask for convergence of a Taylor series or for an initial-boundary value problem to
have a classical solution.
-/

@[expose] public section

namespace Domains.Biology.Biophysics

open scoped Matrix
open WantedExt.Biology.LtiTransferIdentifiabilityWanted

/-- A constant-coefficient system on a line with `m` species, reaction matrix `A`, diagonal
transport and scalar observation `cᵀu`. The equation for species `s` is
`∂ₜuₛ = Dₛ ∂ₓ²uₛ - vₛ ∂ₓuₛ + (A u)ₛ`. All coefficients are real.

Source: [A. P. Browning et al., *Structural identifiability analysis of linear
reaction-advection-diffusion processes in mathematical biology* (§§2.2, 2.4, linear terms of
(7) and scalar observation)][browning2024radV3]. -/
structure LinearRAD (m : ℕ) where
  /-- Matrix of reaction rates. -/
  reaction : Matrix (Fin m) (Fin m) ℝ
  /-- Species diffusivities. -/
  diffusion : Fin m → ℝ
  /-- Advection velocities, with the transport term on the left. -/
  velocity : Fin m → ℝ
  /-- Coefficients of the measured linear combination. -/
  observation : Fin m → ℝ

namespace LinearRAD

variable {m : ℕ}

/-- The formal time derivative of a spatial jet. At `(i,s)`, `z` records `∂ₓⁱuₛ` and
`M.timeDerivative z` records `∂ₓⁱ∂ₜuₛ` at the same point.

Source: [A. P. Browning et al., *Structural identifiability analysis of linear
reaction-advection-diffusion processes in mathematical biology* (§2.4 and Appendix A,
steps 1–5)][browning2024radV3]. -/
noncomputable def timeDerivative (M : LinearRAD m) (z : ℕ × Fin m → ℝ) : ℕ × Fin m → ℝ :=
  fun (i, s) => M.diffusion s * z (i + 2, s) - M.velocity s * z (i + 1, s) +
    (M.reaction *ᵥ fun r => z (i, r)) s

/-- The observed jet `∂ₓⁱ∂ₜʲ(cᵀu)` at the point with spatial jet `z`. Both indices start at
zero. One application of `timeDerivative` represents one time differentiation of all species.

Source: [A. P. Browning et al., *Structural identifiability analysis of linear
reaction-advection-diffusion processes in mathematical biology* (§§2.1–2.4, derivative
convention on p. 5 and initial data in (13))][browning2024radV3]. -/
noncomputable def outputJet (M : LinearRAD m) (z : ℕ × Fin m → ℝ) (i j : ℕ) : ℝ :=
  M.observation ⬝ᵥ fun s => (M.timeDerivative^[j] z) (i, s)

/-- Two cell phases with rates `k₁, k₂` and diffusivities `D₁, D₂`. Red cells enter the green
phase at rate `k₁`; a green cell divides into two red cells at rate `k₂`. Only the sum of the
two densities is observed.

Source: [A. P. Browning et al., *Structural identifiability analysis of linear
reaction-advection-diffusion processes in mathematical biology* (§2.1,
(1)–(2))][browning2024radV3]. -/
noncomputable def cellCycle (k₁ k₂ D₁ D₂ : ℝ) : LinearRAD 2 where
  reaction := !![-k₁, 2 * k₂; k₁, -k₂]
  diffusion := ![D₁, D₂]
  velocity := 0
  observation := ![1, 1]

/-- The spatially homogeneous cell-cycle model as a linear system without inputs. The four
real coordinates are the two rates followed by the unknown initial red and green densities.
The single output is the total density.

Source: [A. P. Browning et al., *Structural identifiability analysis of linear
reaction-advection-diffusion processes in mathematical biology* (§2.1, (1)–(2) and the
homogeneous case following (6))][browning2024radV3]. -/
noncomputable def cellCycleODE : LTIStructure 2 0 1 4 where
  Theta := Set.univ
  Theta_open := isOpen_univ
  A := fun θ => (cellCycle (θ 0) (θ 1) 0 0).reaction
  B := fun _ => 0
  C := fun θ => Matrix.of fun _ => (cellCycle (θ 0) (θ 1) 0 0).observation
  x0 := fun θ => ![θ 2, θ 3]

end LinearRAD

end Domains.Biology.Biophysics
