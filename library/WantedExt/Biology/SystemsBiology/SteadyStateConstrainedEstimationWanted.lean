/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Order.LocalExtr
public import Domains.Biology.SystemsBiology.SteadyStateConstrainedEstimation
public import MathlibExt.Analysis.Control.NonlinearControl
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# Steady-state sensitivities and retraction to the steady-state manifold

Let `ẋ = f(x, θ, u)` with `f` continuously differentiable, state `x ∈ ℝ^{n_x}`, parameters
`θ ∈ ℝ^{n_θ}` and input `u ∈ ℝ^{n_u}`. Experiments `e` start at steady states `x_s^e` of control
inputs `u_c^e`, and parameters are fitted by minimizing an objective `J(θ, x_s^1, …, x_s^E)`
subject to `f(x_s^e, θ, u_c^e) = 0`. The target `steadyStateSensitivity_and_retraction` states:

1. a locally exponentially stable steady state has invertible `∂f/∂x`, is locally a `C¹`
   function `x_s(θ, u)`, and has sensitivity `S = ∂x_s/∂θ = -(∂f/∂x)⁻¹ ∂f/∂θ`; the first-order
   expansion of `θ ↦ x_s(θ, u)`; solutions of `dx/dr = S(θ + rΔθ, x, u) Δθ` stay on the
   steady-state manifold;
2. the reduced objective `θ ↦ J(θ, x_s^1(θ), …)` has derivative
   `∂J/∂θ + ∑_e ∂J/∂x_s^e S(θ, x_s^e, u_c^e)`;
3. the system `dθ/dr = -g`, `dx_s^e/dr = Ŝ dθ/dr + λ f(x_s^e, θ, u_c^e)` with
   `Ŝ = -(∂f/∂x)⁺ ∂f/∂θ`: `Ŝ = S` on the manifold, `J` decreases along trajectories on the
   manifold for a descent direction, and for the gradient direction a local optimum with Hurwitz
   `∂f/∂x` and a strictly convex reduced objective is a locally asymptotically stable
   equilibrium for some `λ > 0`; if the reduced objective does not depend on some parameter,
   nearby optima are equilibria and the optimum is not asymptotically stable.

## Encoding

* The definitions used here are in
  `Domains.Biology.SystemsBiology.SteadyStateConstrainedEstimation`.
* Spaces are coordinate spaces `Fin n → ℝ`. Partial derivatives are Fréchet derivatives of the
  partial maps (`stateJac`, `paramJac`). The inverse in `S` is `ContinuousLinearMap.inverse`
  (zero at a non-invertible map); `S` is only used where `∂f/∂x` is invertible. `Ŝ` uses
  `Matrix.moorePenrose` of the matrix of `∂f/∂x`.
* Local exponential stability is `MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable`, relative
  to forward solutions. That notion holds vacuously when nearby solutions blow up (for
  `ẋ = x³` at `0`, where `∂f/∂x = 0`), so `IsStableSteadyState` also asks that every initial state
  near the steady state has a forward solution; with it, the notion agrees with Khalil's.
* "Smooth" in part 1 is read as `C¹`, the regularity of `f`. The expansion with remainder
  `O(r²)` needs more than `C¹`: for `f(x, θ) = θ |θ|^{1/2} - x`, which is `C¹`, the steady state
  `x_s(θ) = θ |θ|^{1/2}` has `S = 0` at `θ = 0` and remainder `|r|^{3/2}`. The target states the
  `O(r²)` expansion under the extra assumption that `f` is `C²`; under `C¹` alone, the derivative
  clause gives the expansion with remainder `o(r)`.
* `J` is `C¹` on `ℝ^{n_θ} × (ℝ^{n_x})^E`, so its gradient is defined; the descent direction `g` in
  the decrease claim is any map with `(dJ/dθ) g ≥ 0` on the manifold.
* Local exponential stability of the steady states at the optimum, which the page glosses as
  Hurwitz `∂f/∂x`, is `Matrix.IsHurwitz` of the matrix of `∂f/∂x`. Local strict convexity of
  `J` in `θ` is strict convexity, on a convex neighbourhood of the optimal `θ`, of the reduced
  objective along continuous steady-state branches through the optimal states. Independence of
  `J` from a parameter is read for the same reduced objective: it is invariant under translation
  of one coordinate of `θ`. (If only `J(θ, x)` ignored `θ_i`, the steady states could still carry
  `θ_i`: `J = (x - 1)²` with `f = θ - x` has the strictly convex reduced objective `(θ - 1)²`.)
* Local asymptotic stability of an equilibrium `p` of (17) is `F p = 0` together with main's
  `MathlibExt.Analysis.Control.IsLocallyAsymptoticallyStable` (Coron, Definition 10.6) for the
  translated field `z ↦ F(z + p)`. That notion constrains every solution on every interval
  `[0, τ)`, which matters because the field of (17) is only continuous when `f` and `J` are
  `C¹`, so solutions need not be unique.

## Source

A. Fiedler, S. Raeth, F. J. Theis, A. Hausser, J. Hasenauer, "Tailored parameter optimization
methods for ordinary differential equation models with steady-state constraints", BMC Systems
Biology 10 (2016), Methods, Eqs. (6)–(18) (https://doi.org/10.1186/s12918-016-0319-7).
-/

@[expose] public section

namespace WantedExt.Biology.SystemsBiology.SteadyStateConstrainedEstimationWanted

open Filter Topology Asymptotics Set MathlibExt.Analysis.ODE MathlibExt.Analysis.Control
open Domains.Biology.SystemsBiology.SteadyStateConstrainedEstimation

variable {nx nθ nu nE : ℕ}

/-- **Steady-state sensitivities and retraction to the steady-state manifold** (Fiedler et al.
2016). Let `f(x, θ, u)` be `C¹` on `ℝ^{n_x} × ℝ^{n_θ} × ℝ^{n_u}`, let `J(θ, x_s^1, …, x_s^E)`
be `C¹`, and let `us = (u_c^1, …, u_c^E)` be the control inputs. Then:

1. **Steady-state sensitivity.** If `x_s` is a locally exponentially stable steady state for
   `(θ, u)` (`IsStableSteadyState`), then `∂f/∂x` is invertible there, and there are open
   `V ∋ (θ, u)`, `W ∋ x_s` and a `C¹` map `x_s(·, ·) : V → W` through `x_s` whose graph is the
   zero set of `f` in `V × W`; at every point of `V`, `∂f/∂x` is invertible and
   `∂x_s/∂θ = S(θ, x_s(θ, u), u) = -(∂f/∂x)⁻¹ ∂f/∂θ` (Eq. (12)). If moreover `f` is `C²`, then
   `x_s(θ + rΔθ, u) = x_s + S r Δθ + O(r²)` as `r → 0`. On an interval `(a, b) ∋ 0`, every
   solution of `dx/dr = S(θ + rΔθ, x, u) Δθ` that starts at a steady state and along which
   `∂f/∂x` stays invertible stays on the steady-state manifold `f(x(r), θ + rΔθ, u) = 0`.
2. **Reduced gradient.** If, near `θ₀`, maps `x^e(θ)` are steady states for `(θ, u_c^e)`,
   continuous at `θ₀`, and locally exponentially stable at `θ₀`, then the reduced objective
   `θ ↦ J(θ, x^1(θ), …, x^E(θ))` has derivative `reducedDeriv` at `θ₀` (Eq. (15)).
3. **Continuous analogue with retraction** (Eq. (17), `retractionField`).
   * `Ŝ = S` at every locally exponentially stable steady state.
   * For a direction `g` with `(dJ/dθ) g ≥ 0` wherever all states are locally exponentially
     stable steady states, and any `λ`, `J` is antitone along every solution of (17) on an
     interval that stays on that part of the manifold.
   * For the gradient direction (`gradientDirection`): let `(θ*, x*)` be a local minimum of `J`
     on the constraint set, with `∂f/∂x (x*^e, θ*, u_c^e)` Hurwitz for every `e`, and let the
     reduced objective along continuous steady-state branches through `x*` be strictly convex
     on a convex neighbourhood of `θ*`. Then for some `λ > 0`, `(θ*, x*)` is an equilibrium of
     (17) and is locally asymptotically stable: main's
     `MathlibExt.Analysis.Control.IsLocallyAsymptoticallyStable` holds for the field of (17)
     translated to `(θ*, x*)`.
   * Under the same hypotheses on the optimum, but with the reduced objective invariant under
     translation of the coordinate `θ_i` (instead of strictly convex), the points
     `(θ* + t e_i, x(θ* + t e_i))` for small `|t|` are local minima of the constrained problem
     and equilibria of (17) for every `λ`, and for no `λ` does
     `MathlibExt.Analysis.Control.IsLocallyAsymptoticallyStable` hold for the field of (17)
     translated to `(θ*, x*)`.

Source: A. Fiedler, S. Raeth, F. J. Theis, A. Hausser, J. Hasenauer, BMC Systems Biology 10
(2016), Methods, Eqs. (12), (15), (17). The `O(r²)` remainder is stated under `C²`; see the
module docstring. -/
theorem_wanted steadyStateSensitivity_and_retraction
    (f : (Fin nx → ℝ) → (Fin nθ → ℝ) → (Fin nu → ℝ) → Fin nx → ℝ)
    (hf : ContDiff ℝ 1
      (fun p : (Fin nx → ℝ) × (Fin nθ → ℝ) × (Fin nu → ℝ) => f p.1 p.2.1 p.2.2))
    (J : (Fin nθ → ℝ) → (Fin nE → Fin nx → ℝ) → ℝ)
    (hJ : ContDiff ℝ 1 (fun p : (Fin nθ → ℝ) × (Fin nE → Fin nx → ℝ) => J p.1 p.2))
    (us : Fin nE → Fin nu → ℝ) :
    -- 1. steady-state sensitivity
    (∀ (xs : Fin nx → ℝ) (θ : Fin nθ → ℝ) (u : Fin nu → ℝ), IsStableSteadyState f xs θ u →
      (stateJac f xs θ u).IsInvertible ∧
      ∃ (V : Set ((Fin nθ → ℝ) × (Fin nu → ℝ))) (W : Set (Fin nx → ℝ))
        (xsf : (Fin nθ → ℝ) × (Fin nu → ℝ) → Fin nx → ℝ),
        IsOpen V ∧ (θ, u) ∈ V ∧ IsOpen W ∧ xs ∈ W ∧ MapsTo xsf V W ∧ xsf (θ, u) = xs ∧
        ContDiffOn ℝ 1 xsf V ∧
        (∀ q ∈ V, ∀ y ∈ W, f y q.1 q.2 = 0 ↔ y = xsf q) ∧
        (∀ q ∈ V, (stateJac f (xsf q) q.1 q.2).IsInvertible ∧
          HasFDerivAt (fun φ => xsf (φ, q.2)) (sensitivity f (xsf q) q.1 q.2) q.1) ∧
        (ContDiff ℝ 2
            (fun p : (Fin nx → ℝ) × (Fin nθ → ℝ) × (Fin nu → ℝ) => f p.1 p.2.1 p.2.2) →
          ∀ Δθ : Fin nθ → ℝ,
            (fun r : ℝ => xsf (θ + r • Δθ, u) - xs - r • sensitivity f xs θ u Δθ) =O[𝓝 0]
              fun r => r ^ 2)) ∧
    (∀ (θ Δθ : Fin nθ → ℝ) (u : Fin nu → ℝ) (a b : ℝ) (y : ℝ → Fin nx → ℝ),
      a < 0 → 0 < b → f (y 0) θ u = 0 →
      (∀ r ∈ Ioo a b, HasDerivAt y (sensitivity f (y r) (θ + r • Δθ) u Δθ) r) →
      (∀ r ∈ Ioo a b, (stateJac f (y r) (θ + r • Δθ) u).IsInvertible) →
      ∀ r ∈ Ioo a b, f (y r) (θ + r • Δθ) u = 0) ∧
    -- 2. reduced gradient
    (∀ (θ₀ : Fin nθ → ℝ) (xb : Fin nE → (Fin nθ → ℝ) → Fin nx → ℝ),
      (∀ e, IsStableSteadyState f (xb e θ₀) θ₀ (us e)) → (∀ e, ContinuousAt (xb e) θ₀) →
      (∀ᶠ θ in 𝓝 θ₀, ∀ e, f (xb e θ) θ (us e) = 0) →
      HasFDerivAt (fun θ => J θ (fun e => xb e θ)) (reducedDeriv f J us θ₀ (fun e => xb e θ₀))
        θ₀) ∧
    -- 3. continuous analogue with retraction: `Ŝ = S` on the manifold
    (∀ (x : Fin nx → ℝ) (θ : Fin nθ → ℝ) (u : Fin nu → ℝ), IsStableSteadyState f x θ u →
      pinvSensitivity f x θ u = sensitivity f x θ u) ∧
    -- `J` decreases along trajectories on the manifold, for a descent direction
    (∀ (g : (Fin nθ → ℝ) → (Fin nE → Fin nx → ℝ) → Fin nθ → ℝ) (lam : ℝ),
      (∀ θ x, (∀ e, IsStableSteadyState f (x e) θ (us e)) →
        0 ≤ reducedDeriv f J us θ x (g θ x)) →
      ∀ (a b : ℝ) (γ : ℝ → (Fin nθ → ℝ) × (Fin nE → Fin nx → ℝ)),
        (∀ r ∈ Ioo a b, HasDerivAt γ (retractionField f us g lam (γ r)) r) →
        (∀ r ∈ Ioo a b, ∀ e, IsStableSteadyState f ((γ r).2 e) (γ r).1 (us e)) →
        AntitoneOn (fun r => J (γ r).1 (γ r).2) (Ioo a b)) ∧
    -- local optima are locally asymptotically stable equilibria, for the gradient direction
    (∀ (θs : Fin nθ → ℝ) (xs : Fin nE → Fin nx → ℝ),
      IsLocalMinOn (fun q : (Fin nθ → ℝ) × (Fin nE → Fin nx → ℝ) => J q.1 q.2)
        {q | ∀ e, f (q.2 e) q.1 (us e) = 0} (θs, xs) →
      (∀ e, f (xs e) θs (us e) = 0) →
      (∀ e, (LinearMap.toMatrix'
        (stateJac f (xs e) θs (us e) : (Fin nx → ℝ) →ₗ[ℝ] Fin nx → ℝ)).IsHurwitz) →
      (∃ V ∈ 𝓝 θs, ∃ xb : Fin nE → (Fin nθ → ℝ) → Fin nx → ℝ,
        (∀ e, ContinuousOn (xb e) V) ∧ (∀ e, xb e θs = xs e) ∧
        (∀ e, ∀ θ ∈ V, f (xb e θ) θ (us e) = 0) ∧
        StrictConvexOn ℝ V (fun θ => J θ (fun e => xb e θ))) →
      ∃ lam > 0, retractionField f us (gradientDirection f J us) lam (θs, xs) = 0 ∧
        IsLocallyAsymptoticallyStable
          (fun z => retractionField f us (gradientDirection f J us) lam (z + (θs, xs)))) ∧
    -- a parameter the reduced objective ignores: a continuum of optimal equilibria
    (∀ (θs : Fin nθ → ℝ) (xs : Fin nE → Fin nx → ℝ),
      IsLocalMinOn (fun q : (Fin nθ → ℝ) × (Fin nE → Fin nx → ℝ) => J q.1 q.2)
        {q | ∀ e, f (q.2 e) q.1 (us e) = 0} (θs, xs) →
      (∀ e, f (xs e) θs (us e) = 0) →
      (∀ e, (LinearMap.toMatrix'
        (stateJac f (xs e) θs (us e) : (Fin nx → ℝ) →ₗ[ℝ] Fin nx → ℝ)).IsHurwitz) →
      ∀ (V : Set (Fin nθ → ℝ)) (xb : Fin nE → (Fin nθ → ℝ) → Fin nx → ℝ), V ∈ 𝓝 θs →
        (∀ e, ContinuousOn (xb e) V) → (∀ e, xb e θs = xs e) →
        (∀ e, ∀ θ ∈ V, f (xb e θ) θ (us e) = 0) →
        ∀ i : Fin nθ, (∀ θ ∈ V, ∀ t : ℝ, θ + t • Pi.single i 1 ∈ V →
          J (θ + t • Pi.single i 1) (fun e => xb e (θ + t • Pi.single i 1)) =
            J θ (fun e => xb e θ)) →
        (∃ δ > 0, ∀ t : ℝ, |t| < δ →
          IsLocalMinOn (fun q : (Fin nθ → ℝ) × (Fin nE → Fin nx → ℝ) => J q.1 q.2)
            {q | ∀ e, f (q.2 e) q.1 (us e) = 0}
            (θs + t • Pi.single i 1, fun e => xb e (θs + t • Pi.single i 1)) ∧
          ∀ lam : ℝ, retractionField f us (gradientDirection f J us) lam
            (θs + t • Pi.single i 1, fun e => xb e (θs + t • Pi.single i 1)) = 0) ∧
        ∀ lam : ℝ, ¬ IsLocallyAsymptoticallyStable
          (fun z => retractionField f us (gradientDirection f J us) lam (z + (θs, xs))))

end WantedExt.Biology.SystemsBiology.SteadyStateConstrainedEstimationWanted
