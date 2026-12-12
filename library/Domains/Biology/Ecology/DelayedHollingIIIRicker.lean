/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.DiscreteDelay
public import MathlibExt.Dynamics.DelayEquilibriumStability
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A delayed predator–prey model with a Holling type III response and Ricker recruitment

Mejías and Sepúlveda model a prey `x` with logistic growth (rate `r`, carrying capacity `K`) and a
predator `y` with mortality `β`, a Holling type III functional response
`γ x² / (a² + x²)` and a maturation delay `τ` with Ricker recruitment `e^{-y/N}`:

  `x'(t) = r (1 - x(t) / K) x(t) - γ x(t)² / (a² + x(t)²) y(t)`,
  `y'(t) = -β y(t) + γ x(t - τ)² / (a² + x(t - τ)²) y(t - τ) e^{-y(t - τ) / N}`.

## Main definitions

* `Params`, `Params.Admissible`: the parameters `r, K, a, γ, β, N`, all positive;
* `Params.rhs`, `Params.IsSolution`: the right-hand side as a delay equation of
  `MathlibExt.Analysis.ODE.DiscreteDelay` with the single delay `τ`, and the solutions with their
  own history on `[-τ, 0]`;
* `Params.IsEquilibrium`: the equilibria `(x, y)`;
* `Params.IsLocallyAsymptoticallyStable`, `Params.IsAbsolutelyStable`: stability of an equilibrium
  for the delay `τ` (`MathlibExt.Dynamics.DelayEquilibriumStability`), and for every delay `τ ≥ 0`;
* `Params.charFun`: the characteristic function `det (λ I - A - e^{-λ τ} B)` of the linearization
  at an equilibrium, from the derivatives of the right-hand side;
* `Params.coeffM`, `coeffN`, `coeffP`, `coeffQ`: the coefficients `m`, `n`, `p`, `q` of the source's
  characteristic equation at a positive equilibrium, and the hypotheses `H1`, `H2`, `H3`, `H4`.

## References

* W. Mejías and D. Sepúlveda, *Stability of a delayed predator-prey model for Puma concolor*,
  Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
  (arXiv:2407.07904v2).
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Domains.Biology.Ecology.DelayedHollingIIIRicker

/-- **The parameters** of the delayed Holling III–Ricker model: the prey growth rate `r`, the
carrying capacity `K`, the half-saturation constant `a` and the maximal consumption rate `γ` of the
predator, its mortality `β` and the Ricker scale `N`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 2, "Model formulation", and Table 1). -/
structure Params where
  /-- The prey growth rate `r`. -/
  r : ℝ
  /-- The carrying capacity `K`. -/
  K : ℝ
  /-- The half-saturation constant `a`. -/
  a : ℝ
  /-- The maximal per capita consumption rate `γ`. -/
  γ : ℝ
  /-- The predator mortality `β`. -/
  β : ℝ
  /-- The Ricker scale `N`. -/
  N : ℝ

namespace Params

variable (P : Params)

/-- **Standing assumptions**: the six parameters are positive.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 2 and Table 1). -/
structure Admissible : Prop where
  r_pos : 0 < P.r
  K_pos : 0 < P.K
  a_pos : 0 < P.a
  γ_pos : 0 < P.γ
  β_pos : 0 < P.β
  N_pos : 0 < P.N

/-- **The Holling type III response** `γ x² / (a² + x²)`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 2, "Model formulation"). -/
noncomputable def response (x : ℝ) : ℝ := P.γ * x ^ 2 / (P.a ^ 2 + x ^ 2)

/-- **The right-hand side** of the model as a delay equation `z'(t) = rhs t z(t) (z(t - τ))` for
`z = (x, y)`: the argument `zd ()` is the delayed state `(x(t - τ), y(t - τ))`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 2, "Model formulation"). -/
noncomputable def rhs (_t : ℝ) (z : ℝ × ℝ) (zd : Unit → ℝ × ℝ) : ℝ × ℝ :=
  (P.r * (1 - z.1 / P.K) * z.1 - P.response z.1 * z.2,
    -P.β * z.2 + P.response (zd ()).1 * (zd ()).2 * Real.exp (-(zd ()).2 / P.N))

/-- **Solutions** with delay `τ` and their own history on `[-τ, 0]`: `z = (x, y)` is continuous on
`[-τ, ∞)` and has at every `t ≥ 0` the right derivative `rhs t z(t) (z(t - τ))`
(`MathlibExt.Analysis.ODE.DiscreteDelay.IsDelaySolution`).

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.1, solution of a functional differential equation). -/
def IsSolution (τ : ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  MathlibExt.Analysis.ODE.DiscreteDelay.IsDelaySolution P.rhs (fun _ : Unit => τ) τ z z

/-- **Equilibria**: `(x, y)` makes both right-hand sides vanish when the delayed state is the
state.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.2, "Equilibrium points"). -/
def IsEquilibrium (x y : ℝ) : Prop :=
  P.r * (1 - x / P.K) * x - P.response x * y = 0 ∧
    -P.β * y + P.response x * y * Real.exp (-y / P.N) = 0

/-- **Local asymptotic stability** of an equilibrium `e` for the delay `τ`: Lyapunov stable and
attracting the solutions whose history on `(-∞, 0]` is close to `e`
(`MathlibExt.Dynamics.DelayEquilibriumStability.IsLocallyAsymptoticallyStable`, with the maximum
norm on `ℝ × ℝ`).

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.2, Definition 1). -/
def IsLocallyAsymptoticallyStable (τ : ℝ) (e : ℝ × ℝ) : Prop :=
  MathlibExt.Dynamics.DelayEquilibriumStability.IsLocallyAsymptoticallyStable (P.IsSolution τ) e

/-- **Absolute stability**: the equilibrium `e` is locally asymptotically stable for every delay
`τ ≥ 0`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.2, Definition 1). -/
def IsAbsolutelyStable (e : ℝ × ℝ) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → P.IsLocallyAsymptoticallyStable τ e

/-- **The linearization at an equilibrium**: the derivative of the right-hand side with respect to
the current state, a linear map of `ℝ × ℝ`. -/
noncomputable def jacobianCurrent (x y : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  fderiv ℝ (fun z : ℝ × ℝ => P.rhs 0 z fun _ => (x, y)) (x, y)

/-- **The linearization at an equilibrium**: the derivative of the right-hand side with respect to
the delayed state, a linear map of `ℝ × ℝ`. -/
noncomputable def jacobianDelayed (x y : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  fderiv ℝ (fun w : ℝ × ℝ => P.rhs 0 (x, y) fun _ => w) (x, y)

/-- **The characteristic function** `det (λ I - A - e^{-λ τ} B)` of the linearization
`z'(t) = A z(t) + B z(t - τ)` at `(x, y)`, with `A = jacobianCurrent` and `B = jacobianDelayed`
written in the standard basis.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.2, "Linearization"). -/
noncomputable def charFun (x y τ : ℝ) (lam : ℂ) : ℂ :=
  let A := P.jacobianCurrent x y
  let B := P.jacobianDelayed x y
  let μ : ℂ := Complex.exp (-lam * τ)
  (lam - (A (1, 0)).1 - μ * (B (1, 0)).1) * (lam - (A (0, 1)).2 - μ * (B (0, 1)).2) -
    ((A (0, 1)).1 + μ * (B (0, 1)).1) * ((A (1, 0)).2 + μ * (B (1, 0)).2)

/-- **The coefficient `m`** of the characteristic equation at a positive equilibrium `(x, y)`:
`r (1 - x / K) (2 a² / (a² + x²) - 1) + β + r x / K`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.3.2, Theorem 4). -/
noncomputable def coeffM (x : ℝ) : ℝ :=
  P.r * (1 - x / P.K) * (2 * P.a ^ 2 / (P.a ^ 2 + x ^ 2) - 1) + P.β + P.r * x / P.K

/-- **The coefficient `n`**: `β (y / N - 1)`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.3.2, Theorem 4). -/
noncomputable def coeffN (y : ℝ) : ℝ := P.β * (y / P.N - 1)

/-- **The quantity `A_*`**: `r (1 - 2 x / K) - 2 γ a² x y / (a² + x²)²`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.3.2, Theorem 4, proof). -/
noncomputable def aStar (x y : ℝ) : ℝ :=
  P.r * (1 - 2 * x / P.K) - 2 * P.γ * P.a ^ 2 * x * y / (P.a ^ 2 + x ^ 2) ^ 2

/-- **The coefficient `p`**: `-β (β - m)`; at an equilibrium it is `-β A_*`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.3.2, Theorem 4). -/
noncomputable def coeffP (x : ℝ) : ℝ := -P.β * (P.β - P.coeffM x)

/-- **The coefficient `q`**: `β (1 - y / N) A_* + 2 β γ a² x y / (a² + x²)²`. The source prints
`q = -β r (1 - 2 x / K)`, which comes from a sign slip in its linearization: it takes
`a₁₂ = +γ x² / (a² + x²)` for the derivative of the prey equation with respect to `y`, whose value
is `-γ x² / (a² + x²)`, and writes `a₁₁ a₂₂` where `b₂₂ a₁₁` belongs. This is the corrected value.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.3.2, Theorem 4, proof). -/
noncomputable def coeffQ (x y : ℝ) : ℝ :=
  P.β * (1 - y / P.N) * P.aStar x y + 2 * P.β * P.γ * P.a ^ 2 * x * y / (P.a ^ 2 + x ^ 2) ^ 2

/-- **Hypothesis (H1)**: `β > γ K² / (a² + K²)`: the mortality exceeds the largest value of the
functional response.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.3.1, Theorem 3). -/
def H1 : Prop := P.γ * P.K ^ 2 / (P.a ^ 2 + P.K ^ 2) < P.β

/-- **Hypothesis (H2)** at `(x, y)`:
`(r x / K + β y / N) / (r (1 - x / K)) > 1 - 2 a² / (a² + x²)`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.3.2, Theorem 4). -/
def H2 (x y : ℝ) : Prop :=
  1 - 2 * P.a ^ 2 / (P.a ^ 2 + x ^ 2) <
    (P.r * x / P.K + P.β * y / P.N) / (P.r * (1 - x / P.K))

/-- **Hypothesis (H3)** at `(x, y)`: `γ x y a² / (a² + x²)² > r (1 - 2 x / K)`.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.3.2, Theorem 4). -/
def H3 (x y : ℝ) : Prop :=
  P.r * (1 - 2 * x / P.K) < P.γ * x * y * P.a ^ 2 / (P.a ^ 2 + x ^ 2) ^ 2

/-- **Hypothesis (H4)** at `(x, y)`: `q < p`. The source's Theorem 4 states (H2) and (H3) only:
with its printed `q`, `p > q` is automatic.

Source: W. Mejías and D. Sepúlveda, "Stability of a delayed predator-prey model for Puma concolor",
Differential Equations and Dynamical Systems (2025), doi:10.1007/s12591-025-00745-x
(arXiv:2407.07904v2, Section 3.3.2, Theorem 4). -/
def H4 (x y : ℝ) : Prop := P.coeffQ x y < P.coeffP x

end Params

end Domains.Biology.Ecology.DelayedHollingIIIRicker
