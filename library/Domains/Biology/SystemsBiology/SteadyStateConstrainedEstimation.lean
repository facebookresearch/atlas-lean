/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose

/-!
# Steady-state constrained parameter estimation: sensitivities and the retraction field

For a vector field `f(x, θ, u)` with state `x ∈ ℝ^{n_x}`, parameters `θ ∈ ℝ^{n_θ}` and input
`u ∈ ℝ^{n_u}`, and an objective `J(θ, x_s^1, …, x_s^E)` over parameters and the steady states of
experiments `e = 1, …, E` with control inputs `u_c^e`, this module defines the objects of the
continuous approach to steady-state constrained parameter estimation:

* `stateJac`, `paramJac`: the partial derivatives `∂f/∂x` and `∂f/∂θ`;
* `sensitivity`: the steady-state sensitivity `S = -(∂f/∂x)⁻¹ ∂f/∂θ`, with
  `ContinuousLinearMap.inverse` (zero at a non-invertible map);
* `pinvSensitivity`: `Ŝ = -(∂f/∂x)⁺ ∂f/∂θ`, with `Matrix.moorePenrose` of the matrix of `∂f/∂x`;
* `IsStableSteadyState`: a locally exponentially stable steady state, in the sense of
  `MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable`, from whose neighbourhood forward
  solutions start (without that clause the stability notion holds vacuously when nearby solutions
  blow up, as for `ẋ = x³` at `0`);
* `reducedDeriv`, `gradientDirection`: the reduced derivative
  `dJ/dθ = ∂J/∂θ + ∑_e ∂J/∂x_s^e S(θ, x_s^e, u_c^e)` and its coordinate vector;
* `retractionField`: the vector field `dθ/dr = -g`,
  `dx_s^e/dr = Ŝ(θ, x_s^e, u_c^e) dθ/dr + λ f(x_s^e, θ, u_c^e)`.

Spaces are coordinate spaces `Fin n → ℝ`.

## Source

A. Fiedler, S. Raeth, F. J. Theis, A. Hausser, J. Hasenauer, "Tailored parameter optimization
methods for ordinary differential equation models with steady-state constraints", BMC Systems
Biology 10 (2016), Methods, Eqs. (12), (15), (17) (https://doi.org/10.1186/s12918-016-0319-7).
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology.SteadyStateConstrainedEstimation

open MathlibExt.Analysis.ODE

variable {nx nθ nu nE : ℕ}

/-- **State Jacobian** `∂f/∂x (x, θ, u)` of a vector field `f(x, θ, u)` on `ℝ^{n_x}` with
parameters `θ ∈ ℝ^{n_θ}` and input `u ∈ ℝ^{n_u}`: the Fréchet derivative of `y ↦ f(y, θ, u)`
at `x`. -/
noncomputable def stateJac (f : (Fin nx → ℝ) → (Fin nθ → ℝ) → (Fin nu → ℝ) → Fin nx → ℝ)
    (x : Fin nx → ℝ) (θ : Fin nθ → ℝ) (u : Fin nu → ℝ) : (Fin nx → ℝ) →L[ℝ] Fin nx → ℝ :=
  fderiv ℝ (fun y => f y θ u) x

/-- **Parameter Jacobian** `∂f/∂θ (x, θ, u)`: the Fréchet derivative of `φ ↦ f(x, φ, u)` at
`θ`. -/
noncomputable def paramJac (f : (Fin nx → ℝ) → (Fin nθ → ℝ) → (Fin nu → ℝ) → Fin nx → ℝ)
    (x : Fin nx → ℝ) (θ : Fin nθ → ℝ) (u : Fin nu → ℝ) : (Fin nθ → ℝ) →L[ℝ] Fin nx → ℝ :=
  fderiv ℝ (fun φ => f x φ u) θ

/-- **Steady-state sensitivity** `S(θ, x, u) = -(∂f/∂x)⁻¹ ∂f/∂θ` (Fiedler et al. 2016,
Eq. (12)), with the inverse taken by `ContinuousLinearMap.inverse` (zero when `∂f/∂x (x, θ, u)`
is not invertible). -/
noncomputable def sensitivity (f : (Fin nx → ℝ) → (Fin nθ → ℝ) → (Fin nu → ℝ) → Fin nx → ℝ)
    (x : Fin nx → ℝ) (θ : Fin nθ → ℝ) (u : Fin nu → ℝ) : (Fin nθ → ℝ) →L[ℝ] Fin nx → ℝ :=
  -((stateJac f x θ u).inverse.comp (paramJac f x θ u))

/-- **Pseudoinverse sensitivity** `Ŝ(θ, x, u) = -(∂f/∂x)⁺ ∂f/∂θ` (Fiedler et al. 2016, after
Eq. (17)), where `(∂f/∂x)⁺` is the Moore–Penrose inverse `Matrix.moorePenrose` of the matrix of
`∂f/∂x (x, θ, u)`. -/
noncomputable def pinvSensitivity
    (f : (Fin nx → ℝ) → (Fin nθ → ℝ) → (Fin nu → ℝ) → Fin nx → ℝ)
    (x : Fin nx → ℝ) (θ : Fin nθ → ℝ) (u : Fin nu → ℝ) : (Fin nθ → ℝ) →L[ℝ] Fin nx → ℝ :=
  -((LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.moorePenrose
      (LinearMap.toMatrix' (stateJac f x θ u : (Fin nx → ℝ) →ₗ[ℝ] Fin nx → ℝ))))).comp
    (paramJac f x θ u))

/-- **Locally exponentially stable steady state.** `x` is a steady state of `ẋ = f(x, θ, u)`
(`f(x, θ, u) = 0`) that is locally exponentially stable in the sense of
`MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable`, and every initial state within some
`r > 0` of `x` has a forward solution (a solution on `[0, ∞)`), so that the stability notion
agrees with Khalil's. -/
def IsStableSteadyState (f : (Fin nx → ℝ) → (Fin nθ → ℝ) → (Fin nu → ℝ) → Fin nx → ℝ)
    (x : Fin nx → ℝ) (θ : Fin nθ → ℝ) (u : Fin nu → ℝ) : Prop :=
  f x θ u = 0 ∧ IsLocallyExponentiallyStable (fun y => f y θ u) x ∧
    ∃ r > 0, ∀ x₀ : Fin nx → ℝ, ‖x₀ - x‖ < r →
      ∃ γ : ℝ → Fin nx → ℝ, γ 0 = x₀ ∧ IsForwardSolution (fun y => f y θ u) γ

/-- **Reduced derivative** `dJ/dθ = ∂J/∂θ + ∑_e ∂J/∂x_s^e S(θ, x_s^e, u_c^e)` (Fiedler et al.
2016, Eq. (15)) at parameters `θ` and states `x = (x_s^1, …, x_s^E)`, for an objective
`J(θ, x_s^1, …, x_s^E)` and control inputs `us = (u_c^1, …, u_c^E)`; `∂J/∂x_s^e` is the Fréchet
derivative of `y ↦ J(θ, x with x_s^e replaced by y)` at `x_s^e`. -/
noncomputable def reducedDeriv (f : (Fin nx → ℝ) → (Fin nθ → ℝ) → (Fin nu → ℝ) → Fin nx → ℝ)
    (J : (Fin nθ → ℝ) → (Fin nE → Fin nx → ℝ) → ℝ) (us : Fin nE → Fin nu → ℝ)
    (θ : Fin nθ → ℝ) (x : Fin nE → Fin nx → ℝ) : (Fin nθ → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (fun φ => J φ x) θ +
    ∑ e, (fderiv ℝ (fun y => J θ (Function.update x e y)) (x e)).comp
      (sensitivity f (x e) θ (us e))

/-- **Gradient direction** `g = (dJ/dθ)ᵀ`: the vector of the reduced derivative `reducedDeriv`
in the standard coordinates of `ℝ^{n_θ}`. -/
noncomputable def gradientDirection
    (f : (Fin nx → ℝ) → (Fin nθ → ℝ) → (Fin nu → ℝ) → Fin nx → ℝ)
    (J : (Fin nθ → ℝ) → (Fin nE → Fin nx → ℝ) → ℝ) (us : Fin nE → Fin nu → ℝ)
    (θ : Fin nθ → ℝ) (x : Fin nE → Fin nx → ℝ) : Fin nθ → ℝ :=
  fun i => reducedDeriv f J us θ x (Pi.single i 1)

/-- **Retraction vector field** of the continuous analogue (Fiedler et al. 2016, Eq. (17)) on
`(θ, x_s^1, …, x_s^E)`, for a direction `g` and a retraction factor `λ`:
`dθ/dr = -g(θ, x_s)` and `dx_s^e/dr = Ŝ(θ, x_s^e, u_c^e) (dθ/dr) + λ f(x_s^e, θ, u_c^e)`, with
`Ŝ = pinvSensitivity`. -/
noncomputable def retractionField
    (f : (Fin nx → ℝ) → (Fin nθ → ℝ) → (Fin nu → ℝ) → Fin nx → ℝ) (us : Fin nE → Fin nu → ℝ)
    (g : (Fin nθ → ℝ) → (Fin nE → Fin nx → ℝ) → Fin nθ → ℝ) (lam : ℝ)
    (p : (Fin nθ → ℝ) × (Fin nE → Fin nx → ℝ)) : (Fin nθ → ℝ) × (Fin nE → Fin nx → ℝ) :=
  (-g p.1 p.2, fun e =>
    pinvSensitivity f (p.2 e) p.1 (us e) (-g p.1 p.2) + lam • f (p.2 e) p.1 (us e))

end Domains.Biology.SystemsBiology.SteadyStateConstrainedEstimation
