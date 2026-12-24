/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Order.Basic
import MathlibExt.Analysis.Control.Barbalat
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.LyapunovIntegral
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import MathlibExt.Analysis.ODE.ThresholdBarrier
import Mathlib.Algebra.Group.Fin.Tuple
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Predator-mediated apparent competition

Two prey species that do not compete directly, with densities `u` and `v`, share a predator with
density `w`:

  `u' = u (1 - u / K₁) - w f₁(u)`,   `v' = v (1 - v / K₂) - w f₂(v)`,
  `w' = w (β₁ f₁(u) + β₂ f₂(v) - θ)`,

with carrying capacities `K₁, K₂`, conversion efficiencies `β₁, β₂`, predator mortality `θ` and
functional responses `f₁, f₂`, either of Holling type I, `fᵢ(s) = αᵢ s`, or of Holling type II,
`fᵢ(s) = γᵢ s / (1 + γᵢ hᵢ s)` (Lou, Tao and Wang, system (1.2) with (1.3) or (1.4)). Put
`Lᵢ = βᵢ fᵢ(Kᵢ)`, `L = L₁ + L₂`, `λᵢ = 1 / (γᵢ hᵢ)` and, for type I,
`θ₀ = max ((1 - α₁ / α₂) L₁) ((1 - α₂ / α₁) L₂)`.

This module defines the model, its equilibria and the global asymptotic stability of an
equilibrium relative to a set of initial states, and proves:

* the equilibrium identities: the field vanishes at the predator-free state `E_uv = (K₁, K₂, 0)`,
  at the semi-coexistence states `P₁`, `P₂` (type I) and `Q₁`, `Q₂` (type II), and at the
  coexistence state `P*` (type I), with the explicit coordinates of the source's Table 1;
* `0 ≤ θ₀ < L`, with `θ₀ = 0` exactly when `α₁ = α₂`; the coordinates of `P*` are all positive
  exactly when `θ₀ < θ < L`, and `P*` is then the only equilibrium with positive coordinates;
* the coordinates of `P₁`, `Q₁` (resp. `P₂`, `Q₂`) off the excluded prey are positive exactly when
  `0 < θ < L₁` (resp. `0 < θ < L₂`);
* the source's Remark 2.2: the parameter regions `Λ₁`, `Λ₂` and `Λ*` of its Theorem 2.2 are
  mutually disjoint;
* the source's Remark 2.1: with `θ = 3/5`, `K₁ = 2`, `K₂ = 3` and `βᵢ = γᵢ = hᵢ = 1`, the type II
  model has no equilibrium with positive coordinates although `0 < θ < L = 17/12`;
* the source's Theorems 2.1 and 2.2, global asymptotic stability relative to the open positive
  orthant: of `E_uv` when `θ ≥ L`; for type I, of `P*` when `θ₀ < θ < L`, and of `P₁` (resp. `P₂`)
  when `α₁ < α₂` (resp. `α₂ < α₁`) and `0 < θ ≤ θ₀`; for type II, of `Q₁` (resp. `Q₂`) when
  `0 < θ < L₁` (resp. `0 < θ < L₂`) and `(K₁, K₂)` lies in `Λ₁` (resp. `Λ₂`), where on the boundary
  `K₂ / f₂(K₂) = w_{Q₁}` (resp. `K₁ / f₁(K₁) = w_{Q₂}`) the excluded prey must start at most at its
  carrying capacity, and of any coexistence equilibrium when `(K₁, K₂)` lies in `Λ*`.

## Main definitions

* `hollingI`, `hollingII`: the functional responses.
* `field`: the vector field, on states `(u, v, w)` written as `Fin 3 → ℝ`.
* `IsGloballyAsymptoticallyStableOn`: Lyapunov stability and attraction for forward solutions
  (`MathlibExt.Analysis.ODE.IsForwardSolution`) starting in a given set.
* `hollingIThreshold`: the threshold `θ₀`.
* `predatorFreeEquilibrium`, `hollingISemiCoexistence₁`, `hollingISemiCoexistence₂`,
  `hollingICoexistence`, `hollingIISemiCoexistence₁`, `hollingIISemiCoexistence₂`: the states
  `E_uv`, `P₁`, `P₂`, `P*`, `Q₁`, `Q₂`.

## Main results

* `field_predatorFreeEquilibrium`, `field_hollingISemiCoexistence₁`,
  `field_hollingISemiCoexistence₂`, `field_hollingICoexistence`,
  `field_hollingIISemiCoexistence₁`, `field_hollingIISemiCoexistence₂`: equilibrium identities.
* `hollingIThreshold_nonneg_lt`, `hollingICoexistence_pos_iff`, `eq_hollingICoexistence`: the
  threshold and the coexistence equilibrium of the type I model.
* `hollingISemiCoexistence₁_pos_iff`, `hollingISemiCoexistence₂_pos_iff`,
  `hollingIISemiCoexistence₁_pos_iff`, `hollingIISemiCoexistence₂_pos_iff`: positivity of the
  semi-coexistence states.
* `disjoint_stabilityRegions`: Remark 2.2.
* `no_coexistence_example`: Remark 2.1.
* `hollingI_isGloballyAsymptoticallyStableOn_semiCoexistence`,
  `hollingI_isGloballyAsymptoticallyStableOn_coexistence`,
  `hollingI_isGloballyAsymptoticallyStableOn_predatorFree`: Theorem 2.1.
* `hollingII_isGloballyAsymptoticallyStableOn_semiCoexistence₁`,
  `hollingII_isGloballyAsymptoticallyStableOn_semiCoexistence₂`,
  `hollingII_isGloballyAsymptoticallyStableOn_coexistence`,
  `hollingII_isGloballyAsymptoticallyStableOn_predatorFree`: Theorem 2.2.
* `hollingII_isGloballyAsymptoticallyStableOn_of_semiCoexistence`,
  `hollingII_isGloballyAsymptoticallyStableOn_of_coexistence`: global stability of a
  semi-coexistence or coexistence equilibrium for handling times `hᵢ ≥ 0`, which covers both
  types.

## Implementation notes

All definitions accept arbitrary real parameters; a quotient by `0` is read as `0`. The
identities need only the nonvanishing hypotheses they list. Solutions are curves with two-sided
derivatives at every `t ≥ 0`, and the stability notion quantifies over such curves: it does not
assert that solutions exist.

The disjointness proof follows the source's Appendix A. Membership in `Λ₁` gives
`w_{Q₁} γ₁ ≤ 1 < γ₂ K₂ / f₂(K₂)`, so `γ₁ < γ₂`, and membership in `Λ₂` gives `γ₂ < γ₁`. For `Λ₂`
and `Λ*`: a coexistence equilibrium has `v* < v_{Q₂}` and `w* < K₁ / f₁(K₁) ≤ w_{Q₂}`; the map
`s ↦ (1 - s / K₂)(1 + γ₂ h₂ s)`, which sends `v*` to `w* γ₂` and `v_{Q₂}` to `w_{Q₂} γ₂`, is a
downward parabola, which forces `v* + v_{Q₂} < K₂ - λ₂`, and this contradicts the two lower bounds
`K₂ ≤ λ₂ + v_{Q₂}` and `K₂ ≤ λ₂ + v*`. The case of `Λ₁` and `Λ*` is symmetric.

The stability proofs use the source's Lyapunov functions, built from the Volterra function
`g(a, x) = x - a - a log (x / a)` (`MathlibExt.Analysis.ODE.LyapunovIntegral.lyapunovIntegral id`),
for handling times `hᵢ ≥ 0`, so that `hᵢ = 0` gives Holling type I. In place of LaSalle's
invariance principle they use a positive lower bound on the dissipation along each solution,
which makes the prey densities converge (`MathlibExt.Analysis.ODE.BarrierDissipation`). The
predator density then converges by Barbălat's lemma, which makes the first prey's rate of change
tend to `0`, or, at `E_uv`, by the convergence of the Lyapunov function. At `Q₁` with
`K₂ / f₂(K₂) < w_{Q₁}`, the excluded prey density eventually stays below the level up to which the
Lyapunov function decreases, and the argument restarts from that time. The results for `Q₂` and
`P₂` follow from those for `Q₁` and `P₁` by exchanging the two prey.

## References

* [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the predator-mediated
  apparent competition I: ODE models*][lou2025apparent]
-/

@[expose] public section

open Filter Topology

namespace Domains.Biology.Ecology.ApparentCompetition

open MathlibExt.Analysis.ODE

/-- **Holling type I functional response.** For real numbers $\alpha$ and $s$, the Holling type I
(linear) functional response with capture rate $\alpha$ at prey density $s$ is $\alpha s$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (eq. (1.3), p. 3)][lou2025apparent], with
$\alpha > 0$. -/
def hollingI (α s : ℝ) : ℝ := α * s

/-- **Holling type II functional response.** For real numbers $\gamma$, $h$ and $s$, the Holling
type II functional response with capture rate $\gamma$ and handling time $h$ at prey density $s$
is $\gamma s / (1 + \gamma h s)$, read as $0$ when $1 + \gamma h s = 0$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (eq. (1.4), p. 3)][lou2025apparent], with
$\gamma, h > 0$. -/
noncomputable def hollingII (γ h s : ℝ) : ℝ := γ * s / (1 + γ * h * s)

/-- **Vector field of the apparent-competition model.** Let $K_1, K_2, \beta_1, \beta_2, \theta$
be real numbers and $f_1, f_2 : \mathbb{R} \to \mathbb{R}$. At a state $(u, v, w)$ of
$\mathbb{R}^3$, with prey densities $u$, $v$ and predator density $w$, the field is

$$\Bigl(u \bigl(1 - \tfrac{u}{K_1}\bigr) - w f_1(u),\ v \bigl(1 - \tfrac{v}{K_2}\bigr) - w f_2(v),\
w \bigl(\beta_1 f_1(u) + \beta_2 f_2(v) - \theta\bigr)\Bigr),$$

with $u / K_1$ read as $0$ when $K_1 = 0$, and $v / K_2$ as $0$ when $K_2 = 0$.

Source: introduced here, for system (1.2) of [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological
consequences of the predator-mediated apparent competition I: ODE models* (eq. (1.2),
p. 3)][lou2025apparent], which is stated there for positive carrying capacities $K_i$, conversion
efficiencies $\beta_i$ and predator mortality $\theta$, with the functional responses of Holling
type I or II. -/
noncomputable def field (K₁ K₂ β₁ β₂ θ : ℝ) (f₁ f₂ : ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (1 - x 0 / K₁) - x 2 * f₁ (x 0),
    x 1 * (1 - x 1 / K₂) - x 2 * f₂ (x 1),
    x 2 * (β₁ * f₁ (x 0) + β₂ * f₂ (x 1) - θ)]

/-- **Global asymptotic stability in the apparent-competition model.** Let
$K_1, K_2, \beta_1, \beta_2, \theta$ be real numbers, $f_1, f_2 : \mathbb{R} \to \mathbb{R}$,
and $F$ the vector field of the apparent-competition model with these data. A forward solution is
a curve $x : \mathbb{R} \to \mathbb{R}^3$ with two-sided derivative $x'(t) = F(x(t))$ at every
$t \ge 0$. For a set $D \subseteq \mathbb{R}^3$ of initial states, a state $e$ is globally
asymptotically stable relative to $D$ when

1. for every $\varepsilon > 0$ there is $\delta > 0$ such that every forward solution with
   $x(0) \in D$ and $\lVert x(0) - e \rVert < \delta$ satisfies
   $\lVert x(t) - e \rVert < \varepsilon$ for all $t \ge 0$, in the maximum norm of
   $\mathbb{R}^3$; and
2. every forward solution with $x(0) \in D$ tends to $e$ as $t \to \infty$.

The definition concerns forward solutions only; it does not assert that any exist.

Source: introduced here, for the global asymptotic stability of equilibria of system (1.2) with
positive initial data in [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (p. 3; Theorems 2.1 and 2.2,
p. 6)][lou2025apparent]. -/
def IsGloballyAsymptoticallyStableOn (K₁ K₂ β₁ β₂ θ : ℝ) (f₁ f₂ : ℝ → ℝ)
    (D : Set (Fin 3 → ℝ)) (e : Fin 3 → ℝ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 3 → ℝ,
      IsForwardSolution (field K₁ K₂ β₁ β₂ θ f₁ f₂) x → x 0 ∈ D → ‖x 0 - e‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - e‖ < ε) ∧
    ∀ x : ℝ → Fin 3 → ℝ, IsForwardSolution (field K₁ K₂ β₁ β₂ θ f₁ f₂) x → x 0 ∈ D →
      Tendsto x atTop (𝓝 e)

/-- **Mortality threshold of the Holling type I apparent-competition model.** For real numbers
$K_1, K_2, \beta_1, \beta_2, \alpha_1, \alpha_2$, put $L_i = \beta_i \alpha_i K_i$, the growth
rate of the predator on prey $i$ at its carrying capacity. The threshold is

$$\theta_0 = \max\Bigl\{\Bigl(1 - \frac{\alpha_1}{\alpha_2}\Bigr) L_1,\
\Bigl(1 - \frac{\alpha_2}{\alpha_1}\Bigr) L_2\Bigr\},$$

with $\alpha_1 / \alpha_2$ read as $0$ when $\alpha_2 = 0$, and $\alpha_2 / \alpha_1$ as $0$ when
$\alpha_1 = 0$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Section 2, p. 4)][lou2025apparent], for
positive parameters. -/
noncomputable def hollingIThreshold (K₁ K₂ β₁ β₂ α₁ α₂ : ℝ) : ℝ :=
  max ((1 - α₁ / α₂) * (β₁ * hollingI α₁ K₁)) ((1 - α₂ / α₁) * (β₂ * hollingI α₂ K₂))

/-- **Predator-free state of the apparent-competition model.** For real numbers $K_1, K_2$, the
state $E_{uv} = (K_1, K_2, 0)$: both prey at their carrying capacities and no predator.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent]. -/
def predatorFreeEquilibrium (K₁ K₂ : ℝ) : Fin 3 → ℝ := ![K₁, K₂, 0]

/-- **Semi-coexistence state $P_1$ of the Holling type I apparent-competition model.** For real
numbers $K_1, \beta_1, \theta, \alpha_1$, put $L_1 = \beta_1 \alpha_1 K_1$. The state, without
the second prey, is

$$P_1 = \Bigl(\frac{\theta}{\alpha_1 \beta_1},\ 0,\ \frac{L_1 - \theta}{\alpha_1 L_1}\Bigr),$$

with a quotient by $0$ read as $0$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent], which lists
it for positive parameters with $0 < \theta < L_1$. -/
noncomputable def hollingISemiCoexistence₁ (K₁ β₁ θ α₁ : ℝ) : Fin 3 → ℝ :=
  ![θ / (α₁ * β₁), 0, (β₁ * hollingI α₁ K₁ - θ) / (α₁ * (β₁ * hollingI α₁ K₁))]

/-- **Semi-coexistence state $P_2$ of the Holling type I apparent-competition model.** For real
numbers $K_2, \beta_2, \theta, \alpha_2$, put $L_2 = \beta_2 \alpha_2 K_2$. The state, without
the first prey, is

$$P_2 = \Bigl(0,\ \frac{\theta}{\alpha_2 \beta_2},\ \frac{L_2 - \theta}{\alpha_2 L_2}\Bigr),$$

with a quotient by $0$ read as $0$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent], which lists
it for positive parameters with $0 < \theta < L_2$. -/
noncomputable def hollingISemiCoexistence₂ (K₂ β₂ θ α₂ : ℝ) : Fin 3 → ℝ :=
  ![0, θ / (α₂ * β₂), (β₂ * hollingI α₂ K₂ - θ) / (α₂ * (β₂ * hollingI α₂ K₂))]

/-- **Coexistence state $P_*$ of the Holling type I apparent-competition model.** For real numbers
$K_1, K_2, \beta_1, \beta_2, \theta, \alpha_1, \alpha_2$, put $L_i = \beta_i \alpha_i K_i$,
$L = L_1 + L_2$ and $M = \alpha_1 L_1 + \alpha_2 L_2$. The state is

$$P_* = \Bigl(\frac{K_1 ((\alpha_2 - \alpha_1) L_2 + \alpha_1 \theta)}{M},\
\frac{K_2 ((\alpha_1 - \alpha_2) L_1 + \alpha_2 \theta)}{M},\ \frac{L - \theta}{M}\Bigr),$$

with a quotient by $0$ read as $0$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (p. 5)][lou2025apparent], for positive
parameters. -/
noncomputable def hollingICoexistence (K₁ K₂ β₁ β₂ θ α₁ α₂ : ℝ) : Fin 3 → ℝ :=
  ![K₁ * ((α₂ - α₁) * (β₂ * hollingI α₂ K₂) + α₁ * θ) /
      (α₁ * (β₁ * hollingI α₁ K₁) + α₂ * (β₂ * hollingI α₂ K₂)),
    K₂ * ((α₁ - α₂) * (β₁ * hollingI α₁ K₁) + α₂ * θ) /
      (α₁ * (β₁ * hollingI α₁ K₁) + α₂ * (β₂ * hollingI α₂ K₂)),
    (β₁ * hollingI α₁ K₁ + β₂ * hollingI α₂ K₂ - θ) /
      (α₁ * (β₁ * hollingI α₁ K₁) + α₂ * (β₂ * hollingI α₂ K₂))]

/-- **Semi-coexistence state $Q_1$ of the Holling type II apparent-competition model.** For real
numbers $K_1, \beta_1, \theta, \gamma_1, h_1$, let $f_1(s) = \gamma_1 s / (1 + \gamma_1 h_1 s)$
and $L_1 = \beta_1 f_1(K_1)$. The state, without the second prey, is

$$Q_1 = \Bigl(\frac{\theta}{(\beta_1 - h_1 \theta) \gamma_1},\ 0,\
\frac{\beta_1 (L_1 - \theta)}{\gamma_1 f_1(K_1) (\beta_1 - h_1 \theta)^2}\Bigr),$$

with a quotient by $0$ read as $0$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent], which lists
it for positive parameters with $0 < \theta < L_1$. -/
noncomputable def hollingIISemiCoexistence₁ (K₁ β₁ θ γ₁ h₁ : ℝ) : Fin 3 → ℝ :=
  ![θ / ((β₁ - h₁ * θ) * γ₁), 0,
    β₁ * (β₁ * hollingII γ₁ h₁ K₁ - θ) / (γ₁ * hollingII γ₁ h₁ K₁ * (β₁ - h₁ * θ) ^ 2)]

/-- **Semi-coexistence state $Q_2$ of the Holling type II apparent-competition model.** For real
numbers $K_2, \beta_2, \theta, \gamma_2, h_2$, let $f_2(s) = \gamma_2 s / (1 + \gamma_2 h_2 s)$
and $L_2 = \beta_2 f_2(K_2)$. The state, without the first prey, is

$$Q_2 = \Bigl(0,\ \frac{\theta}{(\beta_2 - h_2 \theta) \gamma_2},\
\frac{\beta_2 (L_2 - \theta)}{\gamma_2 f_2(K_2) (\beta_2 - h_2 \theta)^2}\Bigr),$$

with a quotient by $0$ read as $0$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent], which lists
it for positive parameters with $0 < \theta < L_2$. -/
noncomputable def hollingIISemiCoexistence₂ (K₂ β₂ θ γ₂ h₂ : ℝ) : Fin 3 → ℝ :=
  ![0, θ / ((β₂ - h₂ * θ) * γ₂),
    β₂ * (β₂ * hollingII γ₂ h₂ K₂ - θ) / (γ₂ * hollingII γ₂ h₂ K₂ * (β₂ - h₂ * θ) ^ 2)]

/-! ### The field at a point and its components -/

section Components

variable {K₁ K₂ β₁ β₂ θ : ℝ} {f₁ f₂ : ℝ → ℝ}

-- The field at the state `(u, v, w)`.
theorem field_vecCons (u v w : ℝ) :
    field K₁ K₂ β₁ β₂ θ f₁ f₂ ![u, v, w] =
      ![u * (1 - u / K₁) - w * f₁ u, v * (1 - v / K₂) - w * f₂ v,
        w * (β₁ * f₁ u + β₂ * f₂ v - θ)] := rfl

-- The components of the field.
theorem field_apply_zero (x : Fin 3 → ℝ) :
    field K₁ K₂ β₁ β₂ θ f₁ f₂ x 0 = x 0 * (1 - x 0 / K₁) - x 2 * f₁ (x 0) := rfl

theorem field_apply_one (x : Fin 3 → ℝ) :
    field K₁ K₂ β₁ β₂ θ f₁ f₂ x 1 = x 1 * (1 - x 1 / K₂) - x 2 * f₂ (x 1) := rfl

theorem field_apply_two (x : Fin 3 → ℝ) :
    field K₁ K₂ β₁ β₂ θ f₁ f₂ x 2 = x 2 * (β₁ * f₁ (x 0) + β₂ * f₂ (x 1) - θ) := rfl

end Components

private theorem vec3_eq_zero {a b c : ℝ} (ha : a = 0) (hb : b = 0) (hc : c = 0) :
    ![a, b, c] = 0 := by
  subst ha hb hc
  simp

-- `K (1 - K / K) = 0` for every real `K`.
private theorem mul_one_sub_div_self (K : ℝ) : K * (1 - K / K) = 0 := by
  rcases eq_or_ne K 0 with h | h
  · simp [h]
  · simp [div_self h]

/-! ### Equilibria -/

/-- **The predator-free state is an equilibrium of the apparent-competition model.** For all
real numbers $K_1, K_2, \beta_1, \beta_2, \theta$ and all $f_1, f_2 : \mathbb{R} \to \mathbb{R}$,
the vector field of the apparent-competition model with these data vanishes at
$E_{uv} = (K_1, K_2, 0)$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent], which lists
$E_{uv}$ as an equilibrium for positive parameters and Holling type I or II responses; the general
form is derived here. -/
theorem field_predatorFreeEquilibrium (K₁ K₂ β₁ β₂ θ : ℝ) (f₁ f₂ : ℝ → ℝ) :
    field K₁ K₂ β₁ β₂ θ f₁ f₂ (predatorFreeEquilibrium K₁ K₂) = 0 := by
  rw [predatorFreeEquilibrium, field_vecCons]
  exact vec3_eq_zero (by simp [mul_one_sub_div_self]) (by simp [mul_one_sub_div_self])
    (zero_mul _)

/-- **$P_1$ is an equilibrium of the Holling type I apparent-competition model.** For real
numbers $K_1 \ne 0$ and $K_2, \beta_1, \beta_2, \theta, \alpha_1, \alpha_2$, the vector field of
the apparent-competition model with responses $f_i(s) = \alpha_i s$ vanishes at
$P_1 = (\theta / (\alpha_1 \beta_1), 0, (L_1 - \theta) / (\alpha_1 L_1))$, where
$L_1 = \beta_1 \alpha_1 K_1$ and a quotient by $0$ is read as $0$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent], which lists
$P_1$ as an equilibrium for positive parameters with $0 < \theta < L_1$; the general form is derived
here. -/
theorem field_hollingISemiCoexistence₁ {K₁ : ℝ} (K₂ β₁ β₂ θ α₁ α₂ : ℝ) (hK₁ : K₁ ≠ 0) :
    field K₁ K₂ β₁ β₂ θ (hollingI α₁) (hollingI α₂) (hollingISemiCoexistence₁ K₁ β₁ θ α₁) =
      0 := by
  rw [hollingISemiCoexistence₁, field_vecCons]
  simp only [hollingI]
  rcases eq_or_ne α₁ 0 with ha | ha
  · simp [ha]
  rcases eq_or_ne β₁ 0 with hb | hb
  · simp [hb]
  apply vec3_eq_zero
  · field_simp
    ring
  · ring
  · field_simp
    ring

/-- **$P_2$ is an equilibrium of the Holling type I apparent-competition model.** For real
numbers $K_2 \ne 0$ and $K_1, \beta_1, \beta_2, \theta, \alpha_1, \alpha_2$, the vector field of
the apparent-competition model with responses $f_i(s) = \alpha_i s$ vanishes at
$P_2 = (0, \theta / (\alpha_2 \beta_2), (L_2 - \theta) / (\alpha_2 L_2))$, where
$L_2 = \beta_2 \alpha_2 K_2$ and a quotient by $0$ is read as $0$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent], which lists
$P_2$ as an equilibrium for positive parameters with $0 < \theta < L_2$; the general form is derived
here. -/
theorem field_hollingISemiCoexistence₂ {K₂ : ℝ} (K₁ β₁ β₂ θ α₁ α₂ : ℝ) (hK₂ : K₂ ≠ 0) :
    field K₁ K₂ β₁ β₂ θ (hollingI α₁) (hollingI α₂) (hollingISemiCoexistence₂ K₂ β₂ θ α₂) =
      0 := by
  rw [hollingISemiCoexistence₂, field_vecCons]
  simp only [hollingI]
  rcases eq_or_ne α₂ 0 with ha | ha
  · simp [ha]
  rcases eq_or_ne β₂ 0 with hb | hb
  · simp [hb]
  apply vec3_eq_zero
  · ring
  · field_simp
    ring
  · field_simp
    ring

/-- **$P_*$ is an equilibrium of the Holling type I apparent-competition model.** For all real
numbers $K_1, K_2, \beta_1, \beta_2, \theta, \alpha_1, \alpha_2$, the vector field of the
apparent-competition model with responses $f_i(s) = \alpha_i s$ vanishes at

$$P_* = \Bigl(\frac{K_1 ((\alpha_2 - \alpha_1) L_2 + \alpha_1 \theta)}{M},\
\frac{K_2 ((\alpha_1 - \alpha_2) L_1 + \alpha_2 \theta)}{M},\ \frac{L - \theta}{M}\Bigr),$$

where $L_i = \beta_i \alpha_i K_i$, $L = L_1 + L_2$, $M = \alpha_1 L_1 + \alpha_2 L_2$ and a
quotient by $0$ is read as $0$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (p. 5)][lou2025apparent], which gives $P_*$ as
the coexistence equilibrium for positive parameters; the general form is derived here. -/
theorem field_hollingICoexistence (K₁ K₂ β₁ β₂ θ α₁ α₂ : ℝ) :
    field K₁ K₂ β₁ β₂ θ (hollingI α₁) (hollingI α₂)
      (hollingICoexistence K₁ K₂ β₁ β₂ θ α₁ α₂) = 0 := by
  rw [hollingICoexistence, field_vecCons]
  simp only [hollingI]
  generalize hD : α₁ * (β₁ * (α₁ * K₁)) + α₂ * (β₂ * (α₂ * K₂)) = D
  rcases eq_or_ne D 0 with h0 | h0
  · simp [h0]
  apply vec3_eq_zero
  · rcases eq_or_ne K₁ 0 with hK | hK
    · simp [hK]
    field_simp
    subst hD
    ring
  · rcases eq_or_ne K₂ 0 with hK | hK
    · simp [hK]
    field_simp
    subst hD
    ring
  · field_simp
    subst hD
    ring

-- The Holling type II response at the prey density `θ / ((β - h θ) γ)` of a semi-coexistence
-- equilibrium is `θ / β`.
private theorem hollingII_semiCoexistence {β θ γ h : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hd : β - h * θ ≠ 0) : hollingII γ h (θ / ((β - h * θ) * γ)) = θ / β := by
  unfold hollingII
  generalize hdd : β - h * θ = d at hd ⊢
  have hu : 1 + γ * h * (θ / (d * γ)) = β / d := by
    field_simp
    subst hdd
    ring
  rw [hu]
  field_simp

/-- **$Q_1$ is an equilibrium of the Holling type II apparent-competition model.** Let
$K_1, K_2, \beta_1, \beta_2, \theta, \gamma_1, h_1, \gamma_2, h_2$ be real numbers with
$K_1 \ne 0$, $\beta_1 \ne 0$ and $1 + \gamma_1 h_1 K_1 \ne 0$, and let
$f_i(s) = \gamma_i s / (1 + \gamma_i h_i s)$ and $L_1 = \beta_1 f_1(K_1)$. The vector field of
the apparent-competition model with responses $f_1, f_2$ vanishes at

$$Q_1 = \Bigl(\frac{\theta}{(\beta_1 - h_1 \theta) \gamma_1},\ 0,\
\frac{\beta_1 (L_1 - \theta)}{\gamma_1 f_1(K_1) (\beta_1 - h_1 \theta)^2}\Bigr),$$

with a quotient by $0$ read as $0$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent], which lists
$Q_1$ as an equilibrium for positive parameters with $0 < \theta < L_1$; the general form is derived
here. -/
theorem field_hollingIISemiCoexistence₁ {K₁ β₁ : ℝ} (K₂ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ) (hK₁ : K₁ ≠ 0)
    (hβ₁ : β₁ ≠ 0) (hK₁' : 1 + γ₁ * h₁ * K₁ ≠ 0) :
    field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)
      (hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁) = 0 := by
  rw [hollingIISemiCoexistence₁, field_vecCons]
  rcases eq_or_ne γ₁ 0 with hγ | hγ
  · simp [hγ, hollingII]
  rcases eq_or_ne (β₁ - h₁ * θ) 0 with hd | hd
  · simp [hd, hollingII]
  rw [hollingII_semiCoexistence hβ₁ hγ hd]
  have h0 : hollingII γ₂ h₂ 0 = 0 := by simp [hollingII]
  rw [h0]
  unfold hollingII
  generalize hdd : β₁ - h₁ * θ = d at hd ⊢
  generalize hcc : 1 + γ₁ * h₁ * K₁ = c at hK₁' ⊢
  apply vec3_eq_zero
  · field_simp
    subst hdd hcc
    ring
  · ring
  · field_simp
    ring

/-- **$Q_2$ is an equilibrium of the Holling type II apparent-competition model.** Let
$K_1, K_2, \beta_1, \beta_2, \theta, \gamma_1, h_1, \gamma_2, h_2$ be real numbers with
$K_2 \ne 0$, $\beta_2 \ne 0$ and $1 + \gamma_2 h_2 K_2 \ne 0$, and let
$f_i(s) = \gamma_i s / (1 + \gamma_i h_i s)$ and $L_2 = \beta_2 f_2(K_2)$. The vector field of
the apparent-competition model with responses $f_1, f_2$ vanishes at

$$Q_2 = \Bigl(0,\ \frac{\theta}{(\beta_2 - h_2 \theta) \gamma_2},\
\frac{\beta_2 (L_2 - \theta)}{\gamma_2 f_2(K_2) (\beta_2 - h_2 \theta)^2}\Bigr),$$

with a quotient by $0$ read as $0$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent], which lists
$Q_2$ as an equilibrium for positive parameters with $0 < \theta < L_2$; the general form is derived
here. -/
theorem field_hollingIISemiCoexistence₂ {K₂ β₂ : ℝ} (K₁ β₁ θ γ₁ h₁ γ₂ h₂ : ℝ) (hK₂ : K₂ ≠ 0)
    (hβ₂ : β₂ ≠ 0) (hK₂' : 1 + γ₂ * h₂ * K₂ ≠ 0) :
    field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)
      (hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂) = 0 := by
  rw [hollingIISemiCoexistence₂, field_vecCons]
  rcases eq_or_ne γ₂ 0 with hγ | hγ
  · simp [hγ, hollingII]
  rcases eq_or_ne (β₂ - h₂ * θ) 0 with hd | hd
  · simp [hd, hollingII]
  rw [hollingII_semiCoexistence hβ₂ hγ hd]
  have h0 : hollingII γ₁ h₁ 0 = 0 := by simp [hollingII]
  rw [h0]
  unfold hollingII
  generalize hdd : β₂ - h₂ * θ = d at hd ⊢
  generalize hcc : 1 + γ₂ * h₂ * K₂ = c at hK₂' ⊢
  apply vec3_eq_zero
  · ring
  · field_simp
    subst hdd hcc
    ring
  · field_simp
    ring

/-! ### The threshold `θ₀` and the coexistence equilibrium of the Holling type I model -/

/-- **Range of the mortality threshold $\theta_0$.** Let $K_1, K_2, \beta_1, \beta_2, \alpha_1,
\alpha_2$ be positive, put $L_i = \beta_i \alpha_i K_i$ and
$\theta_0 = \max\{(1 - \alpha_1 / \alpha_2) L_1, (1 - \alpha_2 / \alpha_1) L_2\}$. Then
$0 \le \theta_0 < L_1 + L_2$, and $\theta_0 = 0$ exactly when $\alpha_1 = \alpha_2$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (p. 5, after Table 1)][lou2025apparent]. -/
theorem hollingIThreshold_nonneg_lt {K₁ K₂ β₁ β₂ α₁ α₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    0 ≤ hollingIThreshold K₁ K₂ β₁ β₂ α₁ α₂ ∧
      hollingIThreshold K₁ K₂ β₁ β₂ α₁ α₂ < β₁ * hollingI α₁ K₁ + β₂ * hollingI α₂ K₂ ∧
      (hollingIThreshold K₁ K₂ β₁ β₂ α₁ α₂ = 0 ↔ α₁ = α₂) := by
  unfold hollingIThreshold hollingI
  have hL₁ : 0 < β₁ * (α₁ * K₁) := by positivity
  have hL₂ : 0 < β₂ * (α₂ * K₂) := by positivity
  have hq₁ : 0 < α₁ / α₂ := div_pos hα₁ hα₂
  have hq₂ : 0 < α₂ / α₁ := div_pos hα₂ hα₁
  have h₁ : (1 - α₁ / α₂) * (β₁ * (α₁ * K₁)) < β₁ * (α₁ * K₁) := by nlinarith
  have h₂ : (1 - α₂ / α₁) * (β₂ * (α₂ * K₂)) < β₂ * (α₂ * K₂) := by nlinarith
  refine ⟨?_, max_lt (by linarith) (by linarith), ⟨fun h0 => ?_, fun h => ?_⟩⟩
  · rcases le_total α₁ α₂ with h | h
    · refine le_max_of_le_left (mul_nonneg ?_ hL₁.le)
      rw [sub_nonneg, div_le_one₀ hα₂]
      exact h
    · refine le_max_of_le_right (mul_nonneg ?_ hL₂.le)
      rw [sub_nonneg, div_le_one₀ hα₁]
      exact h
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hpos : 0 < (1 - α₁ / α₂) * (β₁ * (α₁ * K₁)) := by
        refine mul_pos ?_ hL₁
        rw [sub_pos, div_lt_one₀ hα₂]
        exact h
      have := le_max_left ((1 - α₁ / α₂) * (β₁ * (α₁ * K₁))) ((1 - α₂ / α₁) * (β₂ * (α₂ * K₂)))
      linarith
    · have hpos : 0 < (1 - α₂ / α₁) * (β₂ * (α₂ * K₂)) := by
        refine mul_pos ?_ hL₂
        rw [sub_pos, div_lt_one₀ hα₁]
        exact h
      have := le_max_right ((1 - α₁ / α₂) * (β₁ * (α₁ * K₁))) ((1 - α₂ / α₁) * (β₂ * (α₂ * K₂)))
      linarith
  · subst h
    simp [div_self hα₁.ne']

-- `(1 - b / a) L < θ` exactly when `(a - b) L < a θ`, for `a > 0`.
private theorem one_sub_div_mul_lt_iff {a b L θ : ℝ} (ha : 0 < a) :
    (1 - b / a) * L < θ ↔ 0 < (b - a) * L + a * θ := by
  have e : a * ((1 - b / a) * L) = (a - b) * L := by
    field_simp
  constructor
  · intro h
    have := mul_lt_mul_of_pos_left h ha
    linarith
  · intro h
    by_contra hle
    push Not at hle
    have := mul_le_mul_of_nonneg_left hle ha.le
    linarith

/-- **When $P_*$ has positive coordinates.** Let $K_1, K_2, \beta_1, \beta_2, \alpha_1, \alpha_2$
be positive and $\theta$ real, put $L_i = \beta_i \alpha_i K_i$, $L = L_1 + L_2$ and
$\theta_0 = \max\{(1 - \alpha_1 / \alpha_2) L_1, (1 - \alpha_2 / \alpha_1) L_2\}$, and let
$P_*$ be the coexistence state of the Holling type I apparent-competition model,
$P_* = (K_1 ((\alpha_2 - \alpha_1) L_2 + \alpha_1 \theta), K_2 ((\alpha_1 - \alpha_2) L_1 +
\alpha_2 \theta), L - \theta) / (\alpha_1 L_1 + \alpha_2 L_2)$. All three coordinates of
$P_*$ are positive exactly when $\theta_0 < \theta < L$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent]. -/
theorem hollingICoexistence_pos_iff {K₁ K₂ β₁ β₂ θ α₁ α₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    (∀ i, 0 < hollingICoexistence K₁ K₂ β₁ β₂ θ α₁ α₂ i) ↔
      hollingIThreshold K₁ K₂ β₁ β₂ α₁ α₂ < θ ∧
        θ < β₁ * hollingI α₁ K₁ + β₂ * hollingI α₂ K₂ := by
  have hD : 0 < α₁ * (β₁ * hollingI α₁ K₁) + α₂ * (β₂ * hollingI α₂ K₂) := by
    simp only [hollingI]
    positivity
  have h0 : 0 < hollingICoexistence K₁ K₂ β₁ β₂ θ α₁ α₂ 0 ↔
      (1 - α₂ / α₁) * (β₂ * hollingI α₂ K₂) < θ := by
    rw [one_sub_div_mul_lt_iff hα₁]
    simp only [hollingICoexistence, Matrix.cons_val_zero]
    rw [div_pos_iff_of_pos_right hD, mul_pos_iff_of_pos_left hK₁]
  have h1 : 0 < hollingICoexistence K₁ K₂ β₁ β₂ θ α₁ α₂ 1 ↔
      (1 - α₁ / α₂) * (β₁ * hollingI α₁ K₁) < θ := by
    rw [one_sub_div_mul_lt_iff hα₂]
    simp only [hollingICoexistence, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_pos_iff_of_pos_right hD, mul_pos_iff_of_pos_left hK₂]
  have h2 : 0 < hollingICoexistence K₁ K₂ β₁ β₂ θ α₁ α₂ 2 ↔
      θ < β₁ * hollingI α₁ K₁ + β₂ * hollingI α₂ K₂ := by
    simp only [hollingICoexistence, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [div_pos_iff_of_pos_right hD, sub_pos]
  rw [hollingIThreshold, max_lt_iff]
  constructor
  · intro h
    exact ⟨⟨h1.1 (h 1), h0.1 (h 0)⟩, h2.1 (h 2)⟩
  · rintro ⟨⟨ha, hb⟩, hc⟩ i
    fin_cases i
    · exact h0.2 hb
    · exact h1.2 ha
    · exact h2.2 hc

/-- **$P_*$ is the only coexistence equilibrium of the Holling type I model.** Let
$K_1, K_2, \beta_1, \beta_2, \alpha_1, \alpha_2$ be positive and $\theta$ real, and put
$L_i = \beta_i \alpha_i K_i$ and $L = L_1 + L_2$. Every state with three positive coordinates
at which the vector field of the apparent-competition model with responses $f_i(s) = \alpha_i s$
vanishes equals
$P_* = (K_1 ((\alpha_2 - \alpha_1) L_2 + \alpha_1 \theta), K_2 ((\alpha_1 - \alpha_2) L_1 +
\alpha_2 \theta), L - \theta) / (\alpha_1 L_1 + \alpha_2 L_2)$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (p. 5)][lou2025apparent]. -/
theorem eq_hollingICoexistence {K₁ K₂ β₁ β₂ θ α₁ α₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {x : Fin 3 → ℝ}
    (hx : ∀ i, 0 < x i) (h : field K₁ K₂ β₁ β₂ θ (hollingI α₁) (hollingI α₂) x = 0) :
    x = hollingICoexistence K₁ K₂ β₁ β₂ θ α₁ α₂ := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [field_apply_zero, Pi.zero_apply, hollingI] at h0
  rw [field_apply_one, Pi.zero_apply, hollingI] at h1
  rw [field_apply_two, Pi.zero_apply, hollingI, hollingI] at h2
  have hx0 := hx 0
  have hx1 := hx 1
  have hx2 := hx 2
  have e0 : x 0 = K₁ * (1 - α₁ * x 2) := by
    have h0' : x 0 * (1 - x 0 / K₁ - α₁ * x 2) = 0 := by linear_combination h0
    have h0'' := (mul_eq_zero.1 h0').resolve_left hx0.ne'
    have : x 0 / K₁ = 1 - α₁ * x 2 := by linarith
    rw [div_eq_iff hK₁.ne'] at this
    linarith
  have e1 : x 1 = K₂ * (1 - α₂ * x 2) := by
    have h1' : x 1 * (1 - x 1 / K₂ - α₂ * x 2) = 0 := by linear_combination h1
    have h1'' := (mul_eq_zero.1 h1').resolve_left hx1.ne'
    have : x 1 / K₂ = 1 - α₂ * x 2 := by linarith
    rw [div_eq_iff hK₂.ne'] at this
    linarith
  have e2 : β₁ * (α₁ * x 0) + β₂ * (α₂ * x 1) - θ = 0 :=
    (mul_eq_zero.1 h2).resolve_left hx2.ne'
  have hD : 0 < α₁ * (β₁ * hollingI α₁ K₁) + α₂ * (β₂ * hollingI α₂ K₂) := by
    simp only [hollingI]
    positivity
  have ew : x 2 * (α₁ * (β₁ * hollingI α₁ K₁) + α₂ * (β₂ * hollingI α₂ K₂)) =
      β₁ * hollingI α₁ K₁ + β₂ * hollingI α₂ K₂ - θ := by
    rw [e0, e1] at e2
    simp only [hollingI]
    linear_combination -e2
  have c0 : x 0 = K₁ * ((α₂ - α₁) * (β₂ * hollingI α₂ K₂) + α₁ * θ) /
      (α₁ * (β₁ * hollingI α₁ K₁) + α₂ * (β₂ * hollingI α₂ K₂)) := by
    rw [eq_div_iff hD.ne', e0]
    simp only [hollingI] at ew ⊢
    linear_combination (-(K₁ * α₁)) * ew
  have c1 : x 1 = K₂ * ((α₁ - α₂) * (β₁ * hollingI α₁ K₁) + α₂ * θ) /
      (α₁ * (β₁ * hollingI α₁ K₁) + α₂ * (β₂ * hollingI α₂ K₂)) := by
    rw [eq_div_iff hD.ne', e1]
    simp only [hollingI] at ew ⊢
    linear_combination (-(K₂ * α₂)) * ew
  have c2 : x 2 = (β₁ * hollingI α₁ K₁ + β₂ * hollingI α₂ K₂ - θ) /
      (α₁ * (β₁ * hollingI α₁ K₁) + α₂ * (β₂ * hollingI α₂ K₂)) := by
    rw [eq_div_iff hD.ne']
    exact ew
  funext i
  fin_cases i
  · exact c0
  · exact c1
  · exact c2


/-! ### Semi-coexistence equilibria in the positive quadrant of their face -/

/-- **When $P_1$ lies in the open face without the second prey.** Let $K_1, \beta_1, \alpha_1$
be positive, $\theta$ real and $L_1 = \beta_1 \alpha_1 K_1$. The first and third coordinates of
$P_1 = (\theta / (\alpha_1 \beta_1), 0, (L_1 - \theta) / (\alpha_1 L_1))$ are both positive
exactly when $0 < \theta < L_1$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent]. -/
theorem hollingISemiCoexistence₁_pos_iff {K₁ β₁ θ α₁ : ℝ} (hK₁ : 0 < K₁) (hβ₁ : 0 < β₁)
    (hα₁ : 0 < α₁) :
    (0 < hollingISemiCoexistence₁ K₁ β₁ θ α₁ 0 ∧ 0 < hollingISemiCoexistence₁ K₁ β₁ θ α₁ 2) ↔
      0 < θ ∧ θ < β₁ * hollingI α₁ K₁ := by
  have hL : 0 < α₁ * (β₁ * hollingI α₁ K₁) := by
    simp only [hollingI]
    positivity
  simp only [hollingISemiCoexistence₁, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [div_pos_iff_of_pos_right (mul_pos hα₁ hβ₁), div_pos_iff_of_pos_right hL, sub_pos]

/-- **When $P_2$ lies in the open face without the first prey.** Let $K_2, \beta_2, \alpha_2$
be positive, $\theta$ real and $L_2 = \beta_2 \alpha_2 K_2$. The second and third coordinates of
$P_2 = (0, \theta / (\alpha_2 \beta_2), (L_2 - \theta) / (\alpha_2 L_2))$ are both positive
exactly when $0 < \theta < L_2$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent]. -/
theorem hollingISemiCoexistence₂_pos_iff {K₂ β₂ θ α₂ : ℝ} (hK₂ : 0 < K₂) (hβ₂ : 0 < β₂)
    (hα₂ : 0 < α₂) :
    (0 < hollingISemiCoexistence₂ K₂ β₂ θ α₂ 1 ∧ 0 < hollingISemiCoexistence₂ K₂ β₂ θ α₂ 2) ↔
      0 < θ ∧ θ < β₂ * hollingI α₂ K₂ := by
  have hL : 0 < α₂ * (β₂ * hollingI α₂ K₂) := by
    simp only [hollingI]
    positivity
  simp only [hollingISemiCoexistence₂, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [div_pos_iff_of_pos_right (mul_pos hα₂ hβ₂), div_pos_iff_of_pos_right hL, sub_pos]

-- For `γ, K > 0` and `h ≥ 0`, `h β F < β` where `F = γ K / (1 + γ h K)`, for `β > 0`.
private theorem mul_hollingII_lt {β γ h K : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 ≤ h)
    (hK : 0 < K) : h * (β * hollingII γ h K) < β := by
  have hA : 0 < 1 + γ * h * K := by positivity
  have e : h * (β * hollingII γ h K) = β * (γ * h * K) / (1 + γ * h * K) := by
    unfold hollingII
    field_simp
  rw [e, div_lt_iff₀ hA]
  nlinarith

-- The semi-coexistence formula: positivity of the prey and predator coordinates.
private theorem semiCoexistence_pos_iff {K β θ γ h : ℝ} (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ)
    (hh : 0 ≤ h) :
    (0 < θ / ((β - h * θ) * γ) ∧
        0 < β * (β * hollingII γ h K - θ) / (γ * hollingII γ h K * (β - h * θ) ^ 2)) ↔
      0 < θ ∧ θ < β * hollingII γ h K := by
  have hF : 0 < hollingII γ h K := by
    unfold hollingII
    positivity
  constructor
  · rintro ⟨hu, hw⟩
    have hd : β - h * θ ≠ 0 := by
      intro hd
      rw [hd] at hw
      simp at hw
    have hden : 0 < γ * hollingII γ h K * (β - h * θ) ^ 2 := by positivity
    rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hβ, sub_pos] at hw
    refine ⟨?_, hw⟩
    by_contra hθ
    push Not at hθ
    have hd' : 0 < (β - h * θ) * γ := by
      have : h * θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh hθ
      have : 0 < β - h * θ := by linarith
      positivity
    have := div_nonpos_of_nonpos_of_nonneg hθ hd'.le
    linarith
  · rintro ⟨hθ, hθL⟩
    have hd : 0 < β - h * θ := by
      have h1 : h * θ ≤ h * (β * hollingII γ h K) := mul_le_mul_of_nonneg_left hθL.le hh
      have h2 := mul_hollingII_lt hβ hγ hh hK
      linarith
    refine ⟨by positivity, ?_⟩
    have : 0 < β * hollingII γ h K - θ := sub_pos.2 hθL
    positivity

/-- **When $Q_1$ lies in the open face without the second prey.** Let $K_1, \beta_1, \gamma_1$
be positive, $h_1 \ge 0$ and $\theta$ real, and let $f_1(s) = \gamma_1 s / (1 + \gamma_1 h_1 s)$
and $L_1 = \beta_1 f_1(K_1)$. The first and third coordinates of
$Q_1 = (\theta / ((\beta_1 - h_1 \theta) \gamma_1), 0, \beta_1 (L_1 - \theta) / (\gamma_1
f_1(K_1) (\beta_1 - h_1 \theta)^2))$, with a quotient by $0$ read as $0$, are both positive
exactly when $0 < \theta < L_1$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent], which
states it for $h_1 > 0$; the case $h_1 = 0$ is derived here. -/
theorem hollingIISemiCoexistence₁_pos_iff {K₁ β₁ θ γ₁ h₁ : ℝ} (hK₁ : 0 < K₁) (hβ₁ : 0 < β₁)
    (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) :
    (0 < hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 0 ∧
        0 < hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 2) ↔
      0 < θ ∧ θ < β₁ * hollingII γ₁ h₁ K₁ :=
  semiCoexistence_pos_iff hK₁ hβ₁ hγ₁ hh₁

/-- **When $Q_2$ lies in the open face without the first prey.** Let $K_2, \beta_2, \gamma_2$
be positive, $h_2 \ge 0$ and $\theta$ real, and let $f_2(s) = \gamma_2 s / (1 + \gamma_2 h_2 s)$
and $L_2 = \beta_2 f_2(K_2)$. The second and third coordinates of
$Q_2 = (0, \theta / ((\beta_2 - h_2 \theta) \gamma_2), \beta_2 (L_2 - \theta) / (\gamma_2
f_2(K_2) (\beta_2 - h_2 \theta)^2))$, with a quotient by $0$ read as $0$, are both positive
exactly when $0 < \theta < L_2$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Table 1, p. 5)][lou2025apparent], which
states it for $h_2 > 0$; the case $h_2 = 0$ is derived here. -/
theorem hollingIISemiCoexistence₂_pos_iff {K₂ β₂ θ γ₂ h₂ : ℝ} (hK₂ : 0 < K₂) (hβ₂ : 0 < β₂)
    (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂) :
    (0 < hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 1 ∧
        0 < hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 2) ↔
      0 < θ ∧ θ < β₂ * hollingII γ₂ h₂ K₂ :=
  semiCoexistence_pos_iff hK₂ hβ₂ hγ₂ hh₂

/-! ### The regions `Λ₁`, `Λ₂` and `Λ*` of the Holling type II model -/

-- The Holling type II response is strictly increasing on `[0, ∞)` for `γ > 0` and `h ≥ 0`.
private theorem hollingII_lt_hollingII {γ h a b : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hab : a < b) : hollingII γ h a < hollingII γ h b := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hA : 0 < 1 + γ * h * a := by positivity
  have hB : 0 < 1 + γ * h * b := by positivity
  unfold hollingII
  rw [div_lt_div_iff₀ hA hB]
  nlinarith [mul_pos hγ (sub_pos.2 hab)]

-- A zero of a prey component with positive prey density `u`: `w γ = (1 - u / K) (1 + γ h u)`.
private theorem mul_gamma_eq_of_prey {K γ h u w : ℝ} (hu : 0 < u) (hA : 0 < 1 + γ * h * u)
    (h0 : u * (1 - u / K) - w * hollingII γ h u = 0) :
    w * γ = (1 - u / K) * (1 + γ * h * u) := by
  unfold hollingII at h0
  have e : w * (γ * u / (1 + γ * h * u)) * (1 + γ * h * u) = w * γ * u := by
    rw [mul_assoc, div_mul_cancel₀ _ hA.ne']
    ring
  have h1 : u * ((1 - u / K) * (1 + γ * h * u) - w * γ) = 0 := by
    linear_combination (1 + γ * h * u) * h0 + e
  have := (mul_eq_zero.1 h1).resolve_left hu.ne'
  linarith

-- The predator component at positive predator density.
private theorem response_eq_of_predator {β₁ β₂ θ w a b : ℝ} (hw : 0 < w)
    (h2 : w * (β₁ * a + β₂ * b - θ) = 0) : β₁ * a + β₂ * b = θ := by
  have := (mul_eq_zero.1 h2).resolve_left hw.ne'
  linarith

-- `K / F(K) = (1 + γ h K) / γ` for the Holling type II response `F`.
private theorem div_hollingII_self {γ h K : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hK : 0 < K) :
    K / hollingII γ h K = (1 + γ * h * K) / γ := by
  have hA : 0 < 1 + γ * h * K := by positivity
  unfold hollingII
  field_simp

-- Facts about `Q₁` for `0 < θ < L₁`.
private theorem semiCoexistence₁_facts {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hβ₁ : 0 < β₁) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hθ : 0 < θ)
    (hθ₁ : θ < β₁ * hollingII γ₁ h₁ K₁) :
    0 < hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 0 ∧
      0 < hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 2 ∧
      hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 2 * γ₁ =
        (1 - hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 0 / K₁) *
          (1 + γ₁ * h₁ * hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 0) ∧
      β₁ * hollingII γ₁ h₁ (hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 0) = θ := by
  obtain ⟨hu, hw⟩ := (hollingIISemiCoexistence₁_pos_iff hK₁ hβ₁ hγ₁ hh₁).2 ⟨hθ, hθ₁⟩
  have hfield := field_hollingIISemiCoexistence₁ (K₁ := K₁) (β₁ := β₁) K₂ β₂ θ γ₁ h₁ γ₂ h₂
    hK₁.ne' hβ₁.ne' (by positivity)
  have h0 := congrFun hfield 0
  have h2 := congrFun hfield 2
  rw [field_apply_zero, Pi.zero_apply] at h0
  rw [field_apply_two, Pi.zero_apply] at h2
  have hv : hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 1 = 0 := rfl
  have hf0 : hollingII γ₂ h₂ 0 = 0 := by simp [hollingII]
  rw [hv, hf0, mul_zero, add_zero] at h2
  refine ⟨hu, hw, mul_gamma_eq_of_prey hu (by positivity) h0, ?_⟩
  have := (mul_eq_zero.1 h2).resolve_left hw.ne'
  linarith

-- Facts about `Q₂` for `0 < θ < L₂`.
private theorem semiCoexistence₂_facts {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₂ : 0 < K₂)
    (hβ₂ : 0 < β₂) (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂) (hθ : 0 < θ)
    (hθ₂ : θ < β₂ * hollingII γ₂ h₂ K₂) :
    0 < hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 1 ∧
      0 < hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 2 ∧
      hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 2 * γ₂ =
        (1 - hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 1 / K₂) *
          (1 + γ₂ * h₂ * hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 1) ∧
      β₂ * hollingII γ₂ h₂ (hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 1) = θ := by
  obtain ⟨hv, hw⟩ := (hollingIISemiCoexistence₂_pos_iff hK₂ hβ₂ hγ₂ hh₂).2 ⟨hθ, hθ₂⟩
  have hfield := field_hollingIISemiCoexistence₂ (K₂ := K₂) (β₂ := β₂) K₁ β₁ θ γ₁ h₁ γ₂ h₂
    hK₂.ne' hβ₂.ne' (by positivity)
  have h1 := congrFun hfield 1
  have h2 := congrFun hfield 2
  rw [field_apply_one, Pi.zero_apply] at h1
  rw [field_apply_two, Pi.zero_apply] at h2
  have hu : hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 0 = 0 := rfl
  have hf0 : hollingII γ₁ h₁ 0 = 0 := by simp [hollingII]
  rw [hu, hf0, mul_zero, zero_add] at h2
  refine ⟨hv, hw, mul_gamma_eq_of_prey hv (by positivity) h1, ?_⟩
  have := (mul_eq_zero.1 h2).resolve_left hw.ne'
  linarith

-- Membership in `Λ₁` forces `γ₁ < γ₂`.
private theorem gamma_lt_of_region₁ {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    (hθ : 0 < θ) (hθ₁ : θ < β₁ * hollingII γ₁ h₁ K₁)
    (hΛ : K₁ ≤ 1 / (γ₁ * h₁) + hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 0)
    (hΛ' : K₂ / hollingII γ₂ h₂ K₂ ≤ hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 2) :
    γ₁ < γ₂ := by
  obtain ⟨hu, hw, hwγ, -⟩ := semiCoexistence₁_facts (K₂ := K₂) (β₂ := β₂) (γ₂ := γ₂) (h₂ := h₂)
    hK₁ hβ₁ hγ₁ hh₁.le hθ hθ₁
  set u := hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 0
  set w := hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 2
  have hc : 0 < γ₁ * h₁ := mul_pos hγ₁ hh₁
  -- `γ₁ h₁ (K₁ - u) ≤ 1`
  have h1 : γ₁ * h₁ * (K₁ - u) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hΛ hc.le
    rw [mul_add, mul_one_div_cancel hc.ne'] at this
    linarith
  -- `w γ₁ ≤ 1`
  have h2 : w * γ₁ ≤ 1 := by
    have e : (1 - u / K₁) * (1 + γ₁ * h₁ * u) * K₁ = (K₁ - u) * (1 + γ₁ * h₁ * u) := by
      field_simp
    have h3 : (K₁ - u) * (1 + γ₁ * h₁ * u) ≤ K₁ := by nlinarith
    rw [hwγ]
    rw [← e] at h3
    nlinarith
  rw [div_hollingII_self hγ₂ hh₂.le hK₂, div_le_iff₀ hγ₂] at hΛ'
  nlinarith [mul_pos (mul_pos hγ₁ hγ₂) (mul_pos hh₂ hK₂)]

-- Membership in `Λ₂` forces `γ₂ < γ₁`.
private theorem gamma_lt_of_region₂ {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂)
    (hθ : 0 < θ) (hθ₂ : θ < β₂ * hollingII γ₂ h₂ K₂)
    (hΛ : K₂ ≤ 1 / (γ₂ * h₂) + hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 1)
    (hΛ' : K₁ / hollingII γ₁ h₁ K₁ ≤ hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 2) :
    γ₂ < γ₁ := by
  obtain ⟨hv, hw, hwγ, -⟩ := semiCoexistence₂_facts (K₁ := K₁) (β₁ := β₁) (γ₁ := γ₁) (h₁ := h₁)
    hK₂ hβ₂ hγ₂ hh₂.le hθ hθ₂
  set v := hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 1
  set w := hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 2
  have hc : 0 < γ₂ * h₂ := mul_pos hγ₂ hh₂
  have h1 : γ₂ * h₂ * (K₂ - v) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hΛ hc.le
    rw [mul_add, mul_one_div_cancel hc.ne'] at this
    linarith
  have h2 : w * γ₂ ≤ 1 := by
    have e : (1 - v / K₂) * (1 + γ₂ * h₂ * v) * K₂ = (K₂ - v) * (1 + γ₂ * h₂ * v) := by
      field_simp
    have h3 : (K₂ - v) * (1 + γ₂ * h₂ * v) ≤ K₂ := by nlinarith
    rw [hwγ]
    rw [← e] at h3
    nlinarith
  rw [div_hollingII_self hγ₁ hh₁.le hK₁, div_le_iff₀ hγ₁] at hΛ'
  nlinarith [mul_pos (mul_pos hγ₂ hγ₁) (mul_pos hh₁ hK₁)]


-- Facts about a coexistence equilibrium `e` of the Holling type II model.
private theorem coexistence_facts {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hγ₁ : 0 < γ₁)
    (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂) {e : Fin 3 → ℝ} (he : ∀ i, 0 < e i)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0) :
    e 2 * γ₁ = (1 - e 0 / K₁) * (1 + γ₁ * h₁ * e 0) ∧
      e 2 * γ₂ = (1 - e 1 / K₂) * (1 + γ₂ * h₂ * e 1) ∧
      β₁ * hollingII γ₁ h₁ (e 0) + β₂ * hollingII γ₂ h₂ (e 1) = θ := by
  have h0 := congrFun hfe 0
  have h1 := congrFun hfe 1
  have h2 := congrFun hfe 2
  rw [field_apply_zero, Pi.zero_apply] at h0
  rw [field_apply_one, Pi.zero_apply] at h1
  rw [field_apply_two, Pi.zero_apply] at h2
  have he0 := he 0
  have he1 := he 1
  exact ⟨mul_gamma_eq_of_prey he0 (by positivity) h0,
    mul_gamma_eq_of_prey he1 (by positivity) h1, response_eq_of_predator (he 2) h2⟩

-- `Λ₁` and `Λ*` are disjoint.
private theorem not_region₁_and_coexistence {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂)
    (hh₂ : 0 < h₂) (hθ : 0 < θ) (hθ₁ : θ < β₁ * hollingII γ₁ h₁ K₁) {e : Fin 3 → ℝ}
    (he : ∀ i, 0 < e i)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0)
    (hΛ : K₁ ≤ 1 / (γ₁ * h₁) + hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 0)
    (hΛ' : K₂ / hollingII γ₂ h₂ K₂ ≤ hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 2)
    (hΛe : K₁ ≤ 1 / (γ₁ * h₁) + e 0) : False := by
  obtain ⟨hu, hw, hwγ, hθu⟩ := semiCoexistence₁_facts (K₂ := K₂) (β₂ := β₂) (γ₂ := γ₂)
    (h₂ := h₂) hK₁ hβ₁ hγ₁ hh₁.le hθ hθ₁
  obtain ⟨he1γ, he2γ, hθe⟩ := coexistence_facts hγ₁ hh₁.le hγ₂ hh₂.le he hfe
  set u := hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 0
  set w := hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 2
  have he0 := he 0
  have he1 := he 1
  have he2 := he 2
  have hc : 0 < γ₁ * h₁ := mul_pos hγ₁ hh₁
  -- the prey density of `e` is below that of `Q₁`
  have hlt : e 0 < u := by
    have hf2 : 0 < hollingII γ₂ h₂ (e 1) := by
      unfold hollingII
      positivity
    have hf : hollingII γ₁ h₁ (e 0) < hollingII γ₁ h₁ u := by
      have : β₁ * hollingII γ₁ h₁ (e 0) < β₁ * hollingII γ₁ h₁ u := by nlinarith
      exact lt_of_mul_lt_mul_left this hβ₁.le
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt' | heq
    · exact absurd (hollingII_lt_hollingII hγ₁ hh₁.le hu.le hlt') (not_lt.2 hf.le)
    · rw [heq] at hf
      exact lt_irrefl _ hf
  -- the predator density of `e` is below that of `Q₁`
  have hwlt : e 2 < w := by
    have hv : e 1 < K₂ := by
      have hA : 0 < 1 + γ₂ * h₂ * e 1 := by positivity
      have : 0 < (1 - e 1 / K₂) * (1 + γ₂ * h₂ * e 1) := by
        rw [← he2γ]
        positivity
      have h1 : 0 < 1 - e 1 / K₂ := pos_of_mul_pos_left this hA.le
      rw [sub_pos, div_lt_one₀ hK₂] at h1
      exact h1
    have h1 : e 2 * γ₂ < 1 + γ₂ * h₂ * K₂ := by
      rw [he2γ]
      have hq : 0 < 1 - e 1 / K₂ := by
        rw [sub_pos, div_lt_one₀ hK₂]
        exact hv
      have hq' : 1 - e 1 / K₂ < 1 := by
        have : 0 < e 1 / K₂ := div_pos he1 hK₂
        linarith
      have hA : 1 + γ₂ * h₂ * e 1 ≤ 1 + γ₂ * h₂ * K₂ := by
        have := mul_le_mul_of_nonneg_left hv.le (mul_pos hγ₂ hh₂).le
        linarith
      have hA0 : 0 < 1 + γ₂ * h₂ * e 1 := by positivity
      nlinarith
    rw [div_hollingII_self hγ₂ hh₂.le hK₂, div_le_iff₀ hγ₂] at hΛ'
    nlinarith
  -- compare `w γ₁` at `e 0` and at `u`
  have hkey : γ₁ * h₁ * (e 0 + u) < γ₁ * h₁ * K₁ - 1 := by
    have h1 : (1 - e 0 / K₁) * (1 + γ₁ * h₁ * e 0) < (1 - u / K₁) * (1 + γ₁ * h₁ * u) := by
      rw [← he1γ, ← hwγ]
      exact mul_lt_mul_of_pos_right hwlt hγ₁
    have e1 : (1 - e 0 / K₁) * (1 + γ₁ * h₁ * e 0) * K₁ =
        (K₁ - e 0) * (1 + γ₁ * h₁ * e 0) := by field_simp
    have e2 : (1 - u / K₁) * (1 + γ₁ * h₁ * u) * K₁ = (K₁ - u) * (1 + γ₁ * h₁ * u) := by
      field_simp
    have h2 := mul_lt_mul_of_pos_right h1 hK₁
    rw [e1, e2] at h2
    have h3 : 0 < (u - e 0) * (γ₁ * h₁ * K₁ - 1 - γ₁ * h₁ * (e 0 + u)) := by nlinarith
    have := pos_of_mul_pos_right h3 (sub_pos.2 hlt).le
    linarith
  have h1 : γ₁ * h₁ * K₁ ≤ 1 + γ₁ * h₁ * u := by
    have := mul_le_mul_of_nonneg_left hΛ hc.le
    rwa [mul_add, mul_one_div_cancel hc.ne'] at this
  have h2 : γ₁ * h₁ * K₁ ≤ 1 + γ₁ * h₁ * e 0 := by
    have := mul_le_mul_of_nonneg_left hΛe hc.le
    rwa [mul_add, mul_one_div_cancel hc.ne'] at this
  nlinarith [mul_pos hc (add_pos he0 hu)]

-- `Λ₂` and `Λ*` are disjoint.
private theorem not_region₂_and_coexistence {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂)
    (hh₂ : 0 < h₂) (hθ : 0 < θ) (hθ₂ : θ < β₂ * hollingII γ₂ h₂ K₂) {e : Fin 3 → ℝ}
    (he : ∀ i, 0 < e i)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0)
    (hΛ : K₂ ≤ 1 / (γ₂ * h₂) + hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 1)
    (hΛ' : K₁ / hollingII γ₁ h₁ K₁ ≤ hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 2)
    (hΛe : K₂ ≤ 1 / (γ₂ * h₂) + e 1) : False := by
  obtain ⟨hv, hw, hwγ, hθv⟩ := semiCoexistence₂_facts (K₁ := K₁) (β₁ := β₁) (γ₁ := γ₁)
    (h₁ := h₁) hK₂ hβ₂ hγ₂ hh₂.le hθ hθ₂
  obtain ⟨he1γ, he2γ, hθe⟩ := coexistence_facts hγ₁ hh₁.le hγ₂ hh₂.le he hfe
  set v := hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 1
  set w := hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 2
  have he0 := he 0
  have he1 := he 1
  have he2 := he 2
  have hc : 0 < γ₂ * h₂ := mul_pos hγ₂ hh₂
  have hlt : e 1 < v := by
    have hf1 : 0 < hollingII γ₁ h₁ (e 0) := by
      unfold hollingII
      positivity
    have hf : hollingII γ₂ h₂ (e 1) < hollingII γ₂ h₂ v := by
      have : β₂ * hollingII γ₂ h₂ (e 1) < β₂ * hollingII γ₂ h₂ v := by nlinarith
      exact lt_of_mul_lt_mul_left this hβ₂.le
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt' | heq
    · exact absurd (hollingII_lt_hollingII hγ₂ hh₂.le hv.le hlt') (not_lt.2 hf.le)
    · rw [heq] at hf
      exact lt_irrefl _ hf
  have hwlt : e 2 < w := by
    have hu : e 0 < K₁ := by
      have hA : 0 < 1 + γ₁ * h₁ * e 0 := by positivity
      have : 0 < (1 - e 0 / K₁) * (1 + γ₁ * h₁ * e 0) := by
        rw [← he1γ]
        positivity
      have h1 : 0 < 1 - e 0 / K₁ := pos_of_mul_pos_left this hA.le
      rw [sub_pos, div_lt_one₀ hK₁] at h1
      exact h1
    have h1 : e 2 * γ₁ < 1 + γ₁ * h₁ * K₁ := by
      rw [he1γ]
      have hq : 0 < 1 - e 0 / K₁ := by
        rw [sub_pos, div_lt_one₀ hK₁]
        exact hu
      have hq' : 1 - e 0 / K₁ < 1 := by
        have : 0 < e 0 / K₁ := div_pos he0 hK₁
        linarith
      have hA : 1 + γ₁ * h₁ * e 0 ≤ 1 + γ₁ * h₁ * K₁ := by
        have := mul_le_mul_of_nonneg_left hu.le (mul_pos hγ₁ hh₁).le
        linarith
      have hA0 : 0 < 1 + γ₁ * h₁ * e 0 := by positivity
      nlinarith
    rw [div_hollingII_self hγ₁ hh₁.le hK₁, div_le_iff₀ hγ₁] at hΛ'
    nlinarith
  have hkey : γ₂ * h₂ * (e 1 + v) < γ₂ * h₂ * K₂ - 1 := by
    have h1 : (1 - e 1 / K₂) * (1 + γ₂ * h₂ * e 1) < (1 - v / K₂) * (1 + γ₂ * h₂ * v) := by
      rw [← he2γ, ← hwγ]
      exact mul_lt_mul_of_pos_right hwlt hγ₂
    have e1 : (1 - e 1 / K₂) * (1 + γ₂ * h₂ * e 1) * K₂ =
        (K₂ - e 1) * (1 + γ₂ * h₂ * e 1) := by field_simp
    have e2 : (1 - v / K₂) * (1 + γ₂ * h₂ * v) * K₂ = (K₂ - v) * (1 + γ₂ * h₂ * v) := by
      field_simp
    have h2 := mul_lt_mul_of_pos_right h1 hK₂
    rw [e1, e2] at h2
    have h3 : 0 < (v - e 1) * (γ₂ * h₂ * K₂ - 1 - γ₂ * h₂ * (e 1 + v)) := by nlinarith
    have := pos_of_mul_pos_right h3 (sub_pos.2 hlt).le
    linarith
  have h1 : γ₂ * h₂ * K₂ ≤ 1 + γ₂ * h₂ * v := by
    have := mul_le_mul_of_nonneg_left hΛ hc.le
    rwa [mul_add, mul_one_div_cancel hc.ne'] at this
  have h2 : γ₂ * h₂ * K₂ ≤ 1 + γ₂ * h₂ * e 1 := by
    have := mul_le_mul_of_nonneg_left hΛe hc.le
    rwa [mul_add, mul_one_div_cancel hc.ne'] at this
  nlinarith [mul_pos hc (add_pos he1 hv)]

/-- **The regions $\Lambda_1$, $\Lambda_2$ and $\Lambda_*$ are mutually disjoint.** Let
$K_1, K_2, \beta_1, \beta_2, \gamma_1, h_1, \gamma_2, h_2, \theta$ be positive, let
$f_i(s) = \gamma_i s / (1 + \gamma_i h_i s)$, $L_i = \beta_i f_i(K_i)$ and
$\lambda_i = 1 / (\gamma_i h_i)$, and let $Q_1 = (u_{Q_1}, 0, w_{Q_1})$ and
$Q_2 = (0, v_{Q_2}, w_{Q_2})$ be the semi-coexistence states of the Holling type II
apparent-competition model, $u_{Q_1} = \theta / ((\beta_1 - h_1 \theta) \gamma_1)$,
$w_{Q_1} = \beta_1 (L_1 - \theta) / (\gamma_1 f_1(K_1) (\beta_1 - h_1 \theta)^2)$ and
symmetrically for $Q_2$. Say that $(K_1, K_2)$ lies in $\Lambda_1$ when
$K_1 \le \lambda_1 + u_{Q_1}$ and $K_2 / f_2(K_2) \le w_{Q_1}$, in $\Lambda_2$ when
$K_2 \le \lambda_2 + v_{Q_2}$ and $K_1 / f_1(K_1) \le w_{Q_2}$, and, for a coexistence
equilibrium $e = (u_*, v_*, w_*)$ (three positive coordinates, a zero of the vector field), in
$\Lambda_*$ when $K_1 \le \lambda_1 + u_*$ and $K_2 \le \lambda_2 + v_*$. Then:

1. if $\theta < L_1$ and $\theta < L_2$, $(K_1, K_2)$ does not lie in both $\Lambda_1$ and
   $\Lambda_2$;
2. if $\theta < L_1$, then for every coexistence equilibrium $e$, $(K_1, K_2)$ does not lie in
   both $\Lambda_1$ and $\Lambda_*$;
3. if $\theta < L_2$, then for every coexistence equilibrium $e$, $(K_1, K_2)$ does not lie in
   both $\Lambda_2$ and $\Lambda_*$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Remark 2.2, p. 6, proved in Appendix A,
pp. 25–26)][lou2025apparent]. -/
theorem disjoint_stabilityRegions {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂)
    (hh₂ : 0 < h₂) (hθ : 0 < θ) :
    (θ < β₁ * hollingII γ₁ h₁ K₁ → θ < β₂ * hollingII γ₂ h₂ K₂ →
      ¬ ((K₁ ≤ 1 / (γ₁ * h₁) + hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 0 ∧
            K₂ / hollingII γ₂ h₂ K₂ ≤ hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 2) ∧
          (K₂ ≤ 1 / (γ₂ * h₂) + hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 1 ∧
            K₁ / hollingII γ₁ h₁ K₁ ≤ hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 2))) ∧
    (θ < β₁ * hollingII γ₁ h₁ K₁ → ∀ e : Fin 3 → ℝ, (∀ i, 0 < e i) →
      field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0 →
      ¬ ((K₁ ≤ 1 / (γ₁ * h₁) + hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 0 ∧
            K₂ / hollingII γ₂ h₂ K₂ ≤ hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 2) ∧
          (K₁ ≤ 1 / (γ₁ * h₁) + e 0 ∧ K₂ ≤ 1 / (γ₂ * h₂) + e 1))) ∧
    (θ < β₂ * hollingII γ₂ h₂ K₂ → ∀ e : Fin 3 → ℝ, (∀ i, 0 < e i) →
      field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0 →
      ¬ ((K₂ ≤ 1 / (γ₂ * h₂) + hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 1 ∧
            K₁ / hollingII γ₁ h₁ K₁ ≤ hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 2) ∧
          (K₁ ≤ 1 / (γ₁ * h₁) + e 0 ∧ K₂ ≤ 1 / (γ₂ * h₂) + e 1))) := by
  refine ⟨fun hθ₁ hθ₂ ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ => ?_, fun hθ₁ e he hfe ⟨⟨h1, h1'⟩, ⟨he1, _⟩⟩ => ?_,
    fun hθ₂ e he hfe ⟨⟨h2, h2'⟩, ⟨_, he2⟩⟩ => ?_⟩
  · have := gamma_lt_of_region₁ (β₂ := β₂) hK₁ hK₂ hβ₁ hγ₁ hh₁ hγ₂ hh₂ hθ hθ₁ h1 h1'
    have := gamma_lt_of_region₂ (β₁ := β₁) hK₁ hK₂ hβ₂ hγ₁ hh₁ hγ₂ hh₂ hθ hθ₂ h2 h2'
    linarith
  · exact not_region₁_and_coexistence hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ hθ hθ₁ he hfe h1 h1' he1
  · exact not_region₂_and_coexistence hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ hθ hθ₂ he hfe h2 h2' he2

/-! ### A Holling type II model without coexistence equilibrium -/

/-- **A Holling type II apparent-competition model without coexistence equilibrium.** Take
$K_1 = 2$, $K_2 = 3$, $\beta_1 = \beta_2 = 1$, $\theta = 3/5$ and the responses
$f_1(s) = f_2(s) = s / (1 + s)$ (capture rates and handling times $1$). Then
$\theta < L = f_1(K_1) + f_2(K_2) = 17/12$, but the vector field of the apparent-competition
model vanishes at no state with three positive coordinates.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Remark 2.1, p. 5)][lou2025apparent]. -/
theorem no_coexistence_example :
    (3 / 5 : ℝ) < 1 * hollingII 1 1 2 + 1 * hollingII 1 1 3 ∧
      ∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) →
        field 2 3 1 1 (3 / 5) (hollingII 1 1) (hollingII 1 1) x ≠ 0 := by
  refine ⟨by norm_num [hollingII], fun x hx hfx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := coexistence_facts (K₁ := 2) (K₂ := 3) (β₁ := 1) (β₂ := 1)
    (θ := 3 / 5) one_pos zero_le_one one_pos zero_le_one hx hfx
  have hu := hx 0
  have hv := hx 1
  set u := x 0
  set v := x 1
  set w := x 2
  unfold hollingII at h3
  have hu1 : (0 : ℝ) < 1 + 1 * 1 * u := by positivity
  have hv1 : (0 : ℝ) < 1 + 1 * 1 * v := by positivity
  have C1 : 2 * u + 2 * v + 7 * u * v = 3 := by
    field_simp at h3
    linarith
  have C2 : 3 * u - 3 * u ^ 2 = 4 * v - 2 * v ^ 2 := by
    have : (1 - u / 2) * (1 + 1 * 1 * u) = (1 - v / 3) * (1 + 1 * 1 * v) := by
      rw [← h1, ← h2]
    field_simp at this
    linarith
  have hv' : v * (2 + 7 * u) = 3 - 2 * u := by linarith
  have hq : 147 * u ^ 4 - 63 * u ^ 3 - 136 * u ^ 2 + 80 * u + 6 = 0 := by
    have : (3 * u - 3 * u ^ 2) * (2 + 7 * u) ^ 2 =
        4 * (v * (2 + 7 * u)) * (2 + 7 * u) - 2 * (v * (2 + 7 * u)) ^ 2 := by
      rw [C2]
      ring
    rw [hv'] at this
    linear_combination -this
  nlinarith [sq_nonneg (u - 7 / 10), sq_nonneg (u ^ 2 - 1 / 2), sq_nonneg (u ^ 2 - u / 5 - 1 / 2),
    mul_pos hu hu]


/-! ### Forward solutions -/

section Solutions

open MathlibExt.Analysis.ODE.BarrierDissipation MathlibExt.Analysis.ODE.LyapunovIntegral

-- The components of a forward solution have the components of the field as derivatives.
private theorem hasDerivAt_component {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution F x) {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    HasDerivAt (fun s => x s i) (F (x t) i) t :=
  hasDerivAt_pi.1 (hx t ht) i

private theorem continuousOn_component {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution F x) (i : Fin 3) : ContinuousOn (fun s => x s i) (Set.Ici 0) :=
  fun _ hs => (hasDerivAt_component hx hs i).continuousAt.continuousWithinAt

-- The Holling type II response factors as `u γ / (1 + γ h u)`.
private theorem hollingII_eq_mul (γ h u : ℝ) : hollingII γ h u = u * (γ / (1 + γ * h * u)) := by
  unfold hollingII
  ring

private theorem one_add_pos {γ h u : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hu : 0 ≤ u) :
    0 < 1 + γ * h * u :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg hγ.le hh) hu)

private theorem continuousWithinAt_hollingII {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) {f : ℝ → ℝ}
    {t : ℝ} (hf : ContinuousWithinAt f (Set.Ici 0) t) (hft : 0 ≤ f t) :
    ContinuousWithinAt (fun s => hollingII γ h (f s)) (Set.Ici 0) t := by
  unfold hollingII
  exact (continuousWithinAt_const.mul hf).div
    (continuousWithinAt_const.add (continuousWithinAt_const.mul hf)) (one_add_pos hγ hh hft).ne'

private theorem hollingII_le_mul {γ h u : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hu : 0 ≤ u) :
    hollingII γ h u ≤ γ * u := by
  unfold hollingII
  exact div_le_self (mul_nonneg hγ.le hu)
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hγ.le hh) hu))

private theorem hollingII_nonneg {γ h u : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hu : 0 ≤ u) :
    0 ≤ hollingII γ h u := by
  unfold hollingII
  exact div_nonneg (mul_nonneg hγ.le hu) (one_add_pos hγ hh hu).le

private theorem continuousAt_hollingII {γ h u : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hu : 0 ≤ u) :
    ContinuousAt (hollingII γ h) u := by
  unfold hollingII
  exact (continuousAt_const.mul continuousAt_id).div
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (one_add_pos hγ hh hu).ne'

-- The Holling type II response is `γ`-Lipschitz on `[0, ∞)` for `h ≥ 0`.
private theorem abs_hollingII_sub_le {γ h a b : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : |hollingII γ h a - hollingII γ h b| ≤ γ * |a - b| := by
  have hA := one_add_pos hγ hh ha
  have hB := one_add_pos hγ hh hb
  have e : hollingII γ h a - hollingII γ h b =
      γ * (a - b) / ((1 + γ * h * a) * (1 + γ * h * b)) := by
    unfold hollingII
    field_simp
    ring
  rw [e, abs_div, abs_mul, abs_of_pos hγ, abs_of_pos (mul_pos hA hB)]
  rw [div_le_iff₀ (mul_pos hA hB)]
  have h1 : 1 ≤ (1 + γ * h * a) * (1 + γ * h * b) := by
    have := mul_nonneg (mul_nonneg hγ.le hh) ha
    have := mul_nonneg (mul_nonneg hγ.le hh) hb
    nlinarith
  have := mul_nonneg hγ.le (abs_nonneg (a - b))
  nlinarith

-- A forward solution of the Holling type II model (handling times `h ≥ 0`) with positive
-- initial densities keeps them positive.
private theorem forwardSolution_pos {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hγ₁ : 0 < γ₁)
    (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂) {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x)
    (h0 : ∀ i, 0 < x 0 i) {t : ℝ} (ht : 0 ≤ t) : ∀ i, 0 < x t i := by
  have hu : ∀ s, 0 ≤ s → 0 < x s 0 := by
    intro s hs
    refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul
      (d := fun s => x s 0)
      (g := fun s => 1 - x s 0 / K₁ - x s 2 * (γ₁ / (1 + γ₁ * h₁ * x s 0)))
      (fun τ hτ => ?_) (fun τ hτ hτ0 => ?_) (h0 0) hs
    · convert hasDerivAt_component hx hτ 0 using 1
      rw [field_apply_zero, hollingII_eq_mul]
      ring
    · have hc0 := continuousOn_component hx 0 τ hτ
      have hc2 := continuousOn_component hx 2 τ hτ
      exact (continuousWithinAt_const.sub (hc0.div_const _)).sub (hc2.mul
        (continuousWithinAt_const.div (continuousWithinAt_const.add
          (continuousWithinAt_const.mul hc0)) (one_add_pos hγ₁ hh₁ hτ0).ne'))
  have hv : ∀ s, 0 ≤ s → 0 < x s 1 := by
    intro s hs
    refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul
      (d := fun s => x s 1)
      (g := fun s => 1 - x s 1 / K₂ - x s 2 * (γ₂ / (1 + γ₂ * h₂ * x s 1)))
      (fun τ hτ => ?_) (fun τ hτ hτ0 => ?_) (h0 1) hs
    · convert hasDerivAt_component hx hτ 1 using 1
      rw [field_apply_one, hollingII_eq_mul]
      ring
    · have hc1 := continuousOn_component hx 1 τ hτ
      have hc2 := continuousOn_component hx 2 τ hτ
      exact (continuousWithinAt_const.sub (hc1.div_const _)).sub (hc2.mul
        (continuousWithinAt_const.div (continuousWithinAt_const.add
          (continuousWithinAt_const.mul hc1)) (one_add_pos hγ₂ hh₂ hτ0).ne'))
  have hw : 0 < x t 2 := by
    refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul
      (d := fun s => x s 2)
      (g := fun s => β₁ * hollingII γ₁ h₁ (x s 0) + β₂ * hollingII γ₂ h₂ (x s 1) - θ)
      (fun τ hτ => ?_) (fun τ hτ _ => ?_) (h0 2) ht
    · convert hasDerivAt_component hx hτ 2 using 1
      rw [field_apply_two]
      ring
    · exact ((continuousWithinAt_const.mul (continuousWithinAt_hollingII hγ₁ hh₁
        (continuousOn_component hx 0 τ hτ) (hu τ hτ).le)).add (continuousWithinAt_const.mul
          (continuousWithinAt_hollingII hγ₂ hh₂ (continuousOn_component hx 1 τ hτ)
            (hv τ hτ).le))).sub continuousWithinAt_const
  intro i
  fin_cases i
  · exact hu t ht
  · exact hv t ht
  · exact hw

-- A prey density of a positive forward solution never exceeds the larger of its initial value
-- and its carrying capacity (adapted from the proof of
-- `Domains.Biology.Ecology.RosenzweigMacArthur.Params.IsSolution.fst_le_max`).
private theorem prey_le_max {K u₀ : ℝ} {f g d : ℝ → ℝ} (hK : 0 < K)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f t * (1 - f t / K) - g t * d t) t) (h0 : f 0 = u₀)
    (hpos : ∀ t, 0 ≤ t → 0 < f t) (hgd : ∀ t, 0 ≤ t → 0 ≤ g t * d t) :
    ∀ t, 0 ≤ t → f t ≤ max u₀ K :=
  MathlibExt.Analysis.ODE.ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := 0) hd
    (h0 ▸ le_max_left _ _) (fun s hs h1 _ => by
      rw [zero_mul]
      have hu := hpos s hs
      have hK' : K < f s := (le_max_right _ _).trans_lt h1
      have h2 : 1 - f s / K < 0 := by
        rw [sub_neg, one_lt_div hK]
        exact hK'
      have h3 := hgd s hs
      nlinarith)

-- A Lipschitz bound in time from a bound on derivatives: the mean value inequality
-- `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on `[0, ∞)`, with absolute values.
private theorem abs_sub_le_of_deriv {f f' : ℝ → ℝ} {M : ℝ}
    (hf : ∀ τ, 0 ≤ τ → HasDerivAt f (f' τ) τ) (hM : ∀ τ, 0 ≤ τ → |f' τ| ≤ M) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : |f t - f s| ≤ M * |t - s| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ => (hf τ hτ).hasDerivWithinAt)
      (fun τ hτ => by rw [Real.norm_eq_abs]; exact hM τ hτ) (Set.mem_Ici.2 hs) (Set.mem_Ici.2 ht)

-- Facts about `lyapunovIntegral id`, the Volterra function `x - a - a log (x / a)` at `x > 0`.
-- The three `id` instances below are the same as the private `id_continuousOn`, `id_pos` and
-- `id_strictMonoOn` of the test module `MathlibExtTest.Analysis.ODE.LyapunovIntegral`.
private theorem li_hc : ContinuousOn (id : ℝ → ℝ) (Set.Ioi 0) := continuousOn_id

private theorem li_hp : ∀ x : ℝ, 0 < x → 0 < id x := fun _ hx => hx

private theorem li_hm : StrictMonoOn (id : ℝ → ℝ) (Set.Ioi 0) := strictMono_id.strictMonoOn _

private theorem li_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 ≤ lyapunovIntegral id a x :=
  lyapunovIntegral_nonneg li_hc li_hp li_hm ha hx

private theorem li_hasDerivAt {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (lyapunovIntegral id a) (1 - a / x) x :=
  hasDerivAt_lyapunovIntegral li_hc li_hp ha hx

-- For `a > 0` and `x > 0`: `x / 2 - a log 2 ≤ g(a, x)` and `a e^{-(C + a) / a} ≤ x` whenever
-- `g(a, x) ≤ C`, for the Volterra function `g(a, x) = x - a - a log (x / a)`; the second bound is
-- `MathlibExt.Biology.Epidemiology.SEIRVital.le_of_volterra_le`, restated for
-- `lyapunovIntegral id`.
private theorem li_lower {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x / 2 - a * Real.log 2 ≤ lyapunovIntegral id a x := by
  rw [lyapunovIntegral_id ha hx]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx (mul_pos two_pos ha))
  have e : Real.log (x / a) = Real.log (x / (2 * a)) + Real.log 2 := by
    rw [← Real.log_mul (div_pos hx (mul_pos two_pos ha)).ne' two_ne_zero]
    congr 1
    field_simp
  have e2 : a * (x / (2 * a) - 1) = x / 2 - a := by
    field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]

private theorem le_of_li_le {a x C : ℝ} (ha : 0 < a) (hx : 0 < x)
    (h : lyapunovIntegral id a x ≤ C) : a * Real.exp (-(C + a) / a) ≤ x := by
  rw [lyapunovIntegral_id ha hx] at h
  have hlog : -(C + a) / a ≤ Real.log (x / a) := by
    rw [div_le_iff₀ ha]
    nlinarith
  have := (Real.le_log_iff_exp_le (div_pos hx ha)).1 hlog
  rw [le_div_iff₀ ha] at this
  linarith

-- A prey component of the field is bounded along bounded positive densities.
private theorem abs_prey_rate_le {K γ h u w B W : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hh : 0 ≤ h)
    (hu : 0 < u) (huB : u ≤ B) (hw : 0 < w) (hwW : w ≤ W) :
    |u * (1 - u / K) - w * hollingII γ h u| ≤ B + B ^ 2 / K + W * (γ * B) := by
  have hB : 0 < B := hu.trans_le huB
  have hf0 := hollingII_nonneg hγ hh hu.le
  have hf1 := hollingII_le_mul hγ hh hu.le
  have h1 : |u * (1 - u / K)| ≤ B + B ^ 2 / K := by
    rw [abs_le]
    have hq : u / K ≤ B / K := div_le_div_of_nonneg_right huB hK.le
    have hq0 : 0 ≤ u / K := div_nonneg hu.le hK.le
    have e : u * (1 - u / K) = u - u * (u / K) := by ring
    have e2 : B ^ 2 / K = B * (B / K) := by ring
    rw [e, e2]
    constructor <;> nlinarith [mul_le_mul huB hq hq0 hB.le]
  have h2 : |w * hollingII γ h u| ≤ W * (γ * B) := by
    rw [abs_of_nonneg (mul_nonneg hw.le hf0)]
    exact mul_le_mul hwW (hf1.trans (mul_le_mul_of_nonneg_left huB hγ.le)) hf0
      (hw.le.trans hwW)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

-- The predator component of the field is bounded along bounded positive densities.
private theorem abs_predator_rate_le {β₁ β₂ θ γ₁ h₁ γ₂ h₂ u v w B₁ B₂ W : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂) (hu : 0 < u)
    (huB : u ≤ B₁) (hv : 0 < v) (hvB : v ≤ B₂) (hw : 0 < w) (hwW : w ≤ W) :
    |w * (β₁ * hollingII γ₁ h₁ u + β₂ * hollingII γ₂ h₂ v - θ)| ≤
      W * (β₁ * (γ₁ * B₁) + β₂ * (γ₂ * B₂) + |θ|) := by
  rw [abs_mul, abs_of_pos hw]
  have hf1 := (hollingII_le_mul hγ₁ hh₁ hu.le).trans (mul_le_mul_of_nonneg_left huB hγ₁.le)
  have hf2 := (hollingII_le_mul hγ₂ hh₂ hv.le).trans (mul_le_mul_of_nonneg_left hvB hγ₂.le)
  have hf1' := hollingII_nonneg hγ₁ hh₁ hu.le
  have hf2' := hollingII_nonneg hγ₂ hh₂ hv.le
  have h1 : |β₁ * hollingII γ₁ h₁ u + β₂ * hollingII γ₂ h₂ v - θ| ≤
      β₁ * (γ₁ * B₁) + β₂ * (γ₂ * B₂) + |θ| := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hf1 hβ₁.le, mul_le_mul_of_nonneg_left hf2 hβ₂.le]
  exact mul_le_mul hwW h1 (abs_nonneg _) (hw.le.trans hwW)

-- A function with a nonpositive derivative within `[0, ∞)` does not increase there
-- (`antitoneOn_of_hasDerivWithinAt_nonpos` on `[0, ∞)`).
private theorem antitoneOn_of_deriv_nonpos_Ici {V W' : ℝ → ℝ}
    (hVd : ∀ τ, 0 ≤ τ → HasDerivWithinAt V (W' τ) (Set.Ici 0) τ)
    (hW' : ∀ τ, 0 ≤ τ → W' τ ≤ 0) : AntitoneOn V (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := W') (convex_Ici 0)
    (fun τ hτ => (hVd τ hτ).continuousWithinAt) (fun τ hτ => ?_) fun τ hτ => ?_
  · rw [interior_Ici] at hτ ⊢
    exact (hVd τ (le_of_lt hτ)).mono Set.Ioi_subset_Ici_self
  · rw [interior_Ici] at hτ
    exact hW' τ (le_of_lt hτ)

-- A function that does not increase on `[0, ∞)` and is nonnegative there converges, to a
-- nonnegative limit (as in the proof of `LyapunovIntegral.tendsto_of_dissipation`).
private theorem exists_tendsto_of_antitoneOn {V : ℝ → ℝ} (hanti : AntitoneOn V (Set.Ici 0))
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t) : ∃ L, 0 ≤ L ∧ Tendsto V atTop (𝓝 L) := by
  set W₁ : ℝ → ℝ := fun t => V (max t 0) with hW₁
  have hanti₁ : Antitone W₁ := fun s t hst =>
    hanti (le_max_right s 0) (le_max_right t 0) (max_le_max hst le_rfl)
  have hbdd : BddBelow (Set.range W₁) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact hV0 _ (le_max_right t 0)⟩
  refine ⟨⨅ t, W₁ t, le_ciInf fun t => hV0 _ (le_max_right t 0),
    (tendsto_atTop_ciInf hanti₁ hbdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [hW₁, max_eq_left ht]

-- Convergence from a quadratic dissipation: if `V ≥ 0` decreases at least at the rate
-- `k (f - a)²` and `f` has a bounded derivative, then `f → a` (the argument of the proof of
-- `LyapunovIntegral.tendsto_of_dissipation`, with the rate `k (f - a)²`).
private theorem tendsto_of_sq_dissipation {V W' f f' : ℝ → ℝ} {a k M : ℝ} (hk : 0 < k)
    (hVd : ∀ τ, 0 ≤ τ → HasDerivWithinAt V (W' τ) (Set.Ici 0) τ)
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t) (hW' : ∀ τ, 0 ≤ τ → W' τ ≤ -(k * (f τ - a) ^ 2))
    (hf : ∀ τ, 0 ≤ τ → HasDerivAt f (f' τ) τ) (hM : ∀ τ, 0 ≤ τ → |f' τ| ≤ M) :
    Tendsto f atTop (𝓝 a) := by
  have hanti := antitoneOn_of_deriv_nonpos_Ici hVd fun τ hτ => by
    have := hW' τ hτ
    have := mul_nonneg hk.le (sq_nonneg (f τ - a))
    linarith
  have hg := tendsto_zero_of_dissipation (W := V) (g := fun t => |f t - a|) (t₀ := 0) (M := M)
    (m := 0) hanti hV0 (fun _ _ => abs_nonneg _) (fun s t hs hst => ?_) (fun ε hε => ?_)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using hg
  · have h1 := abs_sub_abs_le_abs_sub (f t - a) (f s - a)
    have h2 := abs_sub_le_of_deriv hf hM hs (hs.trans hst)
    rw [abs_of_nonneg (sub_nonneg.2 hst)] at h2
    have h3 : f t - a - (f s - a) = f t - f s := by ring
    rw [h3] at h1
    linarith
  · refine ⟨k * ε ^ 2, mul_pos hk (pow_pos hε 2), fun s t hs hst hgε => ?_⟩
    refine le_sub_of_deriv_le hs hst hVd fun τ hτ => ?_
    have h1 := hW' τ (le_trans hs hτ.1)
    have h2 : ε ^ 2 ≤ (f τ - a) ^ 2 := by
      rw [← sq_abs (f τ - a)]
      exact pow_le_pow_left₀ hε.le (hgε τ hτ) 2
    have := mul_le_mul_of_nonneg_left h2 hk.le
    linarith

end Solutions

/-! ### Global stability of the predator-free state for `θ ≥ L` -/

section PredatorFree

open MathlibExt.Analysis.ODE.BarrierDissipation MathlibExt.Analysis.ODE.LyapunovIntegral

-- The Lyapunov function `V = Γ₁ g(K₁, u) + Γ₂ g(K₂, v) + w` of the predator-free state, with
-- `Γᵢ = βᵢ / (1 + γᵢ hᵢ Kᵢ)` and the Volterra function `g`.
private noncomputable def lyapunovPredatorFree (K₁ K₂ β₁ β₂ γ₁ h₁ γ₂ h₂ : ℝ)
    (y : Fin 3 → ℝ) : ℝ :=
  β₁ / (1 + γ₁ * h₁ * K₁) * lyapunovIntegral id K₁ (y 0) +
    β₂ / (1 + γ₂ * h₂ * K₂) * lyapunovIntegral id K₂ (y 1) + y 2

-- The orbital derivative of `V` is at most `-Γ₁ (u - K₁)² / K₁ - Γ₂ (v - K₂)² / K₂` when
-- `θ ≥ L` (the source's Lemma 5.2).
private theorem lyapunovPredatorFree_deriv_le {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ u v w : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hθL : β₁ * hollingII γ₁ h₁ K₁ + β₂ * hollingII γ₂ h₂ K₂ ≤ θ) :
    β₁ / (1 + γ₁ * h₁ * K₁) * ((1 - K₁ / u) * (u * (1 - u / K₁) - w * hollingII γ₁ h₁ u)) +
        β₂ / (1 + γ₂ * h₂ * K₂) * ((1 - K₂ / v) * (v * (1 - v / K₂) - w * hollingII γ₂ h₂ v)) +
        w * (β₁ * hollingII γ₁ h₁ u + β₂ * hollingII γ₂ h₂ v - θ) ≤
      -(β₁ / (1 + γ₁ * h₁ * K₁) * (u - K₁) ^ 2 / K₁) -
        β₂ / (1 + γ₂ * h₂ * K₂) * (v - K₂) ^ 2 / K₂ := by
  have hA₁ := one_add_pos hγ₁ hh₁ hK₁.le
  have hA₂ := one_add_pos hγ₂ hh₂ hK₂.le
  have hB₁ := one_add_pos hγ₁ hh₁ hu.le
  have hB₂ := one_add_pos hγ₂ hh₂ hv.le
  have hneg : w * (β₁ * hollingII γ₁ h₁ K₁ + β₂ * hollingII γ₂ h₂ K₂ - θ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw.le (by linarith)
  have key : β₁ / (1 + γ₁ * h₁ * K₁) * ((1 - K₁ / u) * (u * (1 - u / K₁) -
        w * hollingII γ₁ h₁ u)) +
      β₂ / (1 + γ₂ * h₂ * K₂) * ((1 - K₂ / v) * (v * (1 - v / K₂) - w * hollingII γ₂ h₂ v)) +
      w * (β₁ * hollingII γ₁ h₁ u + β₂ * hollingII γ₂ h₂ v - θ) =
      -(β₁ / (1 + γ₁ * h₁ * K₁) * (u - K₁) ^ 2 / K₁) -
        β₂ / (1 + γ₂ * h₂ * K₂) * (v - K₂) ^ 2 / K₂ +
        w * (β₁ * hollingII γ₁ h₁ K₁ + β₂ * hollingII γ₂ h₂ K₂ - θ) := by
    unfold hollingII
    generalize hA₁' : 1 + γ₁ * h₁ * K₁ = A₁ at hA₁ ⊢
    generalize hA₂' : 1 + γ₂ * h₂ * K₂ = A₂ at hA₂ ⊢
    generalize hB₁' : 1 + γ₁ * h₁ * u = B₁ at hB₁ ⊢
    generalize hB₂' : 1 + γ₂ * h₂ * v = B₂ at hB₂ ⊢
    field_simp
    subst hA₁' hA₂' hB₁' hB₂'
    ring
  rw [key]
  linarith

-- Along a forward solution with positive densities, `V` has the orbital derivative, and it is at
-- most `-Γ₁ (u - K₁)² / K₁ - Γ₂ (v - K₂)² / K₂`.
private theorem exists_hasDerivAt_lyapunovPredatorFree {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂)
    (hθL : β₁ * hollingII γ₁ h₁ K₁ + β₂ * hollingII γ₂ h₂ K₂ ≤ θ) {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x)
    (h0 : ∀ i, 0 < x 0 i) {t : ℝ} (ht : 0 ≤ t) :
    ∃ V' : ℝ, HasDerivAt (fun s => lyapunovPredatorFree K₁ K₂ β₁ β₂ γ₁ h₁ γ₂ h₂ (x s)) V' t ∧
      V' ≤ -(β₁ / (1 + γ₁ * h₁ * K₁) * (x t 0 - K₁) ^ 2 / K₁) -
        β₂ / (1 + γ₂ * h₂ * K₂) * (x t 1 - K₂) ^ 2 / K₂ := by
  have hpos := forwardSolution_pos hγ₁ hh₁ hγ₂ hh₂ hx h0 ht
  have d0 := (li_hasDerivAt hK₁ (hpos 0)).comp t (hasDerivAt_component hx ht 0)
  have d1 := (li_hasDerivAt hK₂ (hpos 1)).comp t (hasDerivAt_component hx ht 1)
  have d2 := hasDerivAt_component hx ht 2
  refine ⟨_, ((d0.const_mul (β₁ / (1 + γ₁ * h₁ * K₁))).add
    (d1.const_mul (β₂ / (1 + γ₂ * h₂ * K₂)))).add d2, ?_⟩
  rw [field_apply_zero, field_apply_one, field_apply_two]
  exact lyapunovPredatorFree_deriv_le hK₁ hK₂ hγ₁ hh₁ hγ₂ hh₂ (hpos 0) (hpos 1) (hpos 2) hθL

-- `V` is nonnegative at positive states, and bounds each of its three terms.
private theorem lyapunovPredatorFree_bounds {K₁ K₂ β₁ β₂ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂)
    (hh₂ : 0 ≤ h₂) {y : Fin 3 → ℝ} (hy : ∀ i, 0 < y i) :
    0 ≤ β₁ / (1 + γ₁ * h₁ * K₁) * lyapunovIntegral id K₁ (y 0) ∧
      0 ≤ β₂ / (1 + γ₂ * h₂ * K₂) * lyapunovIntegral id K₂ (y 1) ∧
      β₁ / (1 + γ₁ * h₁ * K₁) * lyapunovIntegral id K₁ (y 0) ≤
        lyapunovPredatorFree K₁ K₂ β₁ β₂ γ₁ h₁ γ₂ h₂ y ∧
      β₂ / (1 + γ₂ * h₂ * K₂) * lyapunovIntegral id K₂ (y 1) ≤
        lyapunovPredatorFree K₁ K₂ β₁ β₂ γ₁ h₁ γ₂ h₂ y ∧
      y 2 ≤ lyapunovPredatorFree K₁ K₂ β₁ β₂ γ₁ h₁ γ₂ h₂ y := by
  have hA₁ := one_add_pos hγ₁ hh₁ hK₁.le
  have hA₂ := one_add_pos hγ₂ hh₂ hK₂.le
  have h1 : 0 ≤ β₁ / (1 + γ₁ * h₁ * K₁) * lyapunovIntegral id K₁ (y 0) :=
    mul_nonneg (div_pos hβ₁ hA₁).le (li_nonneg hK₁ (hy 0))
  have h2 : 0 ≤ β₂ / (1 + γ₂ * h₂ * K₂) * lyapunovIntegral id K₂ (y 1) :=
    mul_nonneg (div_pos hβ₂ hA₂).le (li_nonneg hK₂ (hy 1))
  have h3 := hy 2
  unfold lyapunovPredatorFree
  exact ⟨h1, h2, by linarith, by linarith, by linarith⟩

-- Along a forward solution with positive initial densities, `V` does not increase.
private theorem lyapunovPredatorFree_antitoneOn {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁)
    (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂)
    (hθL : β₁ * hollingII γ₁ h₁ K₁ + β₂ * hollingII γ₂ h₂ K₂ ≤ θ) {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x)
    (h0 : ∀ i, 0 < x 0 i) :
    AntitoneOn (fun s => lyapunovPredatorFree K₁ K₂ β₁ β₂ γ₁ h₁ γ₂ h₂ (x s)) (Set.Ici 0) := by
  have hA₁ := one_add_pos hγ₁ hh₁ hK₁.le
  have hA₂ := one_add_pos hγ₂ hh₂ hK₂.le
  choose V' hV' hV'le using fun t (ht : 0 ≤ t) =>
    exists_hasDerivAt_lyapunovPredatorFree hK₁ hK₂ hγ₁ hh₁ hγ₂ hh₂ hθL hx h0 ht
  intro s hs t _ hst
  have := le_sub_of_deriv_le (c := 0) (w := fun τ => if h : 0 ≤ τ then V' τ h else 0) hs hst
    (fun τ hτ => by simpa [hτ] using (hV' τ hτ).hasDerivWithinAt) (fun τ hτ => by
      have hτ0 : 0 ≤ τ := le_trans hs hτ.1
      simp only [hτ0, dite_true]
      have h1 : 0 ≤ β₁ / (1 + γ₁ * h₁ * K₁) * (x τ 0 - K₁) ^ 2 / K₁ := by positivity
      have h2 : 0 ≤ β₂ / (1 + γ₂ * h₂ * K₂) * (x τ 1 - K₂) ^ 2 / K₂ := by positivity
      linarith [hV'le τ hτ0])
  linarith

-- Every forward solution with positive initial densities tends to `E_uv` when `θ ≥ L`.
private theorem tendsto_predatorFree {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂)
    (hh₂ : 0 ≤ h₂) (hθL : β₁ * hollingII γ₁ h₁ K₁ + β₂ * hollingII γ₂ h₂ K₂ ≤ θ)
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x)
    (h0 : ∀ i, 0 < x 0 i) : Tendsto x atTop (𝓝 (predatorFreeEquilibrium K₁ K₂)) := by
  set F := field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) with hF
  set V : ℝ → ℝ := fun s => lyapunovPredatorFree K₁ K₂ β₁ β₂ γ₁ h₁ γ₂ h₂ (x s) with hV
  have hpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i := fun t ht =>
    forwardSolution_pos hγ₁ hh₁ hγ₂ hh₂ hx h0 ht
  have hanti : AntitoneOn V (Set.Ici 0) :=
    lyapunovPredatorFree_antitoneOn hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ hθL hx h0
  choose V' hV' hV'le using fun t (ht : 0 ≤ t) =>
    exists_hasDerivAt_lyapunovPredatorFree hK₁ hK₂ hγ₁ hh₁ hγ₂ hh₂ hθL hx h0 ht
  set W' : ℝ → ℝ := fun τ => if h : 0 ≤ τ then V' τ h else 0 with hW'
  have hVd : ∀ τ, 0 ≤ τ → HasDerivWithinAt V (W' τ) (Set.Ici 0) τ := fun τ hτ => by
    simpa [hW', hτ] using (hV' τ hτ).hasDerivWithinAt
  have hA₁ := one_add_pos hγ₁ hh₁ hK₁.le
  have hA₂ := one_add_pos hγ₂ hh₂ hK₂.le
  set Γ₁ := β₁ / (1 + γ₁ * h₁ * K₁) with hΓ₁def
  set Γ₂ := β₂ / (1 + γ₂ * h₂ * K₂) with hΓ₂def
  have hΓ₁ : 0 < Γ₁ := div_pos hβ₁ hA₁
  have hΓ₂ : 0 < Γ₂ := div_pos hβ₂ hA₂
  have hW'le : ∀ τ, 0 ≤ τ →
      W' τ ≤ -(Γ₁ * (x τ 0 - K₁) ^ 2 / K₁) - Γ₂ * (x τ 1 - K₂) ^ 2 / K₂ := fun τ hτ => by
    simpa [hW', hτ] using hV'le τ hτ
  have hbd : ∀ t, 0 ≤ t → 0 ≤ Γ₁ * lyapunovIntegral id K₁ (x t 0) ∧
      0 ≤ Γ₂ * lyapunovIntegral id K₂ (x t 1) ∧ x t 2 ≤ V t := fun t ht => by
    obtain ⟨h1, h2, -, -, h5⟩ :=
      lyapunovPredatorFree_bounds hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ (hpos t ht)
    exact ⟨h1, h2, h5⟩
  have hV0 : ∀ t, 0 ≤ t → 0 ≤ V t := fun t ht => by
    obtain ⟨h1, h2, -⟩ := hbd t ht
    have h3 := hpos t ht 2
    simp only [hV, lyapunovPredatorFree]
    linarith
  have hwC : ∀ t, 0 ≤ t → x t 2 ≤ V 0 := fun t ht =>
    ((hbd t ht).2.2).trans (hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht)
  have hub : ∀ t, 0 ≤ t → x t 0 ≤ max (x 0 0) K₁ :=
    prey_le_max (g := fun t => x t 2) (d := fun t => hollingII γ₁ h₁ (x t 0)) hK₁
      (fun t ht => hasDerivAt_component hx ht 0) rfl (fun t ht => hpos t ht 0)
      (fun t ht => mul_nonneg (hpos t ht 2).le (hollingII_nonneg hγ₁ hh₁ (hpos t ht 0).le))
  have hvb : ∀ t, 0 ≤ t → x t 1 ≤ max (x 0 1) K₂ :=
    prey_le_max (g := fun t => x t 2) (d := fun t => hollingII γ₂ h₂ (x t 1)) hK₂
      (fun t ht => hasDerivAt_component hx ht 1) rfl (fun t ht => hpos t ht 1)
      (fun t ht => mul_nonneg (hpos t ht 2).le (hollingII_nonneg hγ₂ hh₂ (hpos t ht 1).le))
  -- the prey densities converge to the carrying capacities
  have hlim₀ : Tendsto (fun t => x t 0) atTop (𝓝 K₁) :=
    tendsto_of_sq_dissipation (k := Γ₁ / K₁) (div_pos hΓ₁ hK₁) hVd hV0 (fun τ hτ => by
      have h1 := hW'le τ hτ
      have h2 : 0 ≤ Γ₂ * (x τ 1 - K₂) ^ 2 / K₂ := by positivity
      have e : Γ₁ / K₁ * (x τ 0 - K₁) ^ 2 = Γ₁ * (x τ 0 - K₁) ^ 2 / K₁ := by ring
      linarith) (fun τ hτ => hasDerivAt_component hx hτ 0) (fun t ht => by
      rw [hF, field_apply_zero]
      exact abs_prey_rate_le hK₁ hγ₁ hh₁ (hpos t ht 0) (hub t ht) (hpos t ht 2) (hwC t ht))
  have hlim₁ : Tendsto (fun t => x t 1) atTop (𝓝 K₂) :=
    tendsto_of_sq_dissipation (k := Γ₂ / K₂) (div_pos hΓ₂ hK₂) hVd hV0 (fun τ hτ => by
      have h1 := hW'le τ hτ
      have h2 : 0 ≤ Γ₁ * (x τ 0 - K₁) ^ 2 / K₁ := by positivity
      have e : Γ₂ / K₂ * (x τ 1 - K₂) ^ 2 = Γ₂ * (x τ 1 - K₂) ^ 2 / K₂ := by ring
      linarith) (fun τ hτ => hasDerivAt_component hx hτ 1) (fun t ht => by
      rw [hF, field_apply_one]
      exact abs_prey_rate_le hK₂ hγ₂ hh₂ (hpos t ht 1) (hvb t ht) (hpos t ht 2) (hwC t ht))
  -- `V` converges, and so does the predator density
  obtain ⟨L, hL0, hVlim⟩ := exists_tendsto_of_antitoneOn hanti hV0
  have hli₀ : Tendsto (fun t => lyapunovIntegral id K₁ (x t 0)) atTop (𝓝 0) := by
    have := (li_hasDerivAt hK₁ hK₁).continuousAt.tendsto.comp hlim₀
    rwa [lyapunovIntegral_self] at this
  have hli₁ : Tendsto (fun t => lyapunovIntegral id K₂ (x t 1)) atTop (𝓝 0) := by
    have := (li_hasDerivAt hK₂ hK₂).continuousAt.tendsto.comp hlim₁
    rwa [lyapunovIntegral_self] at this
  have hlim₂ : Tendsto (fun t => x t 2) atTop (𝓝 L) := by
    have := (hVlim.sub (hli₀.const_mul Γ₁)).sub (hli₁.const_mul Γ₂)
    rw [mul_zero, mul_zero, sub_zero, sub_zero] at this
    refine this.congr fun t => ?_
    simp only [hV, lyapunovPredatorFree]
    ring
  -- the limit `L` vanishes: otherwise the first prey density would decrease at a positive rate
  have hL : L = 0 := by
    by_contra hLne
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLne)
    have hfK : 0 < hollingII γ₁ h₁ K₁ := by
      unfold hollingII
      positivity
    have hd : Tendsto (fun t => F (x t) 0) atTop
        (𝓝 (K₁ * (1 - K₁ / K₁) - L * hollingII γ₁ h₁ K₁)) := by
      simp only [hF, field_apply_zero]
      exact (hlim₀.mul (tendsto_const_nhds.sub (hlim₀.div_const K₁))).sub
        (hlim₂.mul ((continuousAt_hollingII hγ₁ hh₁ hK₁.le).tendsto.comp hlim₀))
    rw [div_self hK₁.ne', sub_self, mul_zero, zero_sub] at hd
    have hc : 0 < L * hollingII γ₁ h₁ K₁ / 2 := by positivity
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (hd.eventually (gt_mem_nhds (show -(L * hollingII γ₁ h₁ K₁) <
        -(L * hollingII γ₁ h₁ K₁ / 2) by linarith)))
    set T₀ := max T 0
    have hT₀ : 0 ≤ T₀ := le_max_right _ _
    set c := L * hollingII γ₁ h₁ K₁ / 2
    have hdrop := le_sub_of_deriv_le (f := fun τ => x τ 0) (w := fun τ => F (x τ) 0) (c := c)
      (s := T₀) (t := T₀ + x T₀ 0 / c + 1) hT₀ (by have := div_pos (hpos T₀ hT₀ 0) hc; linarith)
      (fun τ hτ => (hasDerivAt_component hx hτ 0).hasDerivWithinAt)
      (fun τ hτ => (hT τ (le_trans (le_max_left _ _) hτ.1)).le)
    have hpos' := hpos (T₀ + x T₀ 0 / c + 1) (by have := div_pos (hpos T₀ hT₀ 0) hc; linarith) 0
    have e : c * (T₀ + x T₀ 0 / c + 1 - T₀) = x T₀ 0 + c := by
      field_simp
      ring
    rw [e] at hdrop
    linarith
  rw [hL] at hlim₂
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · exact hlim₀
  · exact hlim₁
  · exact hlim₂

-- `E_uv` is Lyapunov stable for forward solutions with positive initial densities when `θ ≥ L`.
private theorem stable_predatorFree {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂)
    (hh₂ : 0 ≤ h₂) (hθL : β₁ * hollingII γ₁ h₁ K₁ + β₂ * hollingII γ₂ h₂ K₂ ≤ θ) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 3 → ℝ,
      IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x →
      x 0 ∈ {y : Fin 3 → ℝ | ∀ i, 0 < y i} → ‖x 0 - predatorFreeEquilibrium K₁ K₂‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - predatorFreeEquilibrium K₁ K₂‖ < ε := by
  intro ε hε
  have hA₁ := one_add_pos hγ₁ hh₁ hK₁.le
  have hA₂ := one_add_pos hγ₂ hh₂ hK₂.le
  set Γ₁ := β₁ / (1 + γ₁ * h₁ * K₁) with hΓ₁def
  set Γ₂ := β₂ / (1 + γ₂ * h₂ * K₂) with hΓ₂def
  have hΓ₁ : 0 < Γ₁ := div_pos hβ₁ hA₁
  have hΓ₂ : 0 < Γ₂ := div_pos hβ₂ hA₂
  set ε' := min ε (min K₁ K₂) / 2 with hε'def
  have hmin : 0 < min ε (min K₁ K₂) := lt_min hε (lt_min hK₁ hK₂)
  have hε' : 0 < ε' := by positivity
  have hε'ε : ε' < ε := by
    have := min_le_left ε (min K₁ K₂)
    linarith
  have hε'₁ : ε' < K₁ := by
    have := (min_le_right ε (min K₁ K₂)).trans (min_le_left K₁ K₂)
    linarith
  have hε'₂ : ε' < K₂ := by
    have := (min_le_right ε (min K₁ K₂)).trans (min_le_right K₁ K₂)
    linarith
  set m₁ := min (lyapunovIntegral id K₁ (K₁ - ε')) (lyapunovIntegral id K₁ (K₁ + ε'))
  set m₂ := min (lyapunovIntegral id K₂ (K₂ - ε')) (lyapunovIntegral id K₂ (K₂ + ε'))
  have hm₁ : 0 < m₁ := lt_min
    (lyapunovIntegral_pos li_hc li_hp li_hm hK₁ (by linarith) (by linarith))
    (lyapunovIntegral_pos li_hc li_hp li_hm hK₁ (by linarith) (by linarith))
  have hm₂ : 0 < m₂ := lt_min
    (lyapunovIntegral_pos li_hc li_hp li_hm hK₂ (by linarith) (by linarith))
    (lyapunovIntegral_pos li_hc li_hp li_hm hK₂ (by linarith) (by linarith))
  set m := min (min (Γ₁ * m₁) (Γ₂ * m₂)) ε' with hmdef
  have hm : 0 < m := lt_min (lt_min (mul_pos hΓ₁ hm₁) (mul_pos hΓ₂ hm₂)) hε'
  -- a small value of `V` at a positive state forces closeness to `E_uv`
  have hclose : ∀ y : Fin 3 → ℝ, (∀ i, 0 < y i) →
      lyapunovPredatorFree K₁ K₂ β₁ β₂ γ₁ h₁ γ₂ h₂ y < m →
        ‖y - predatorFreeEquilibrium K₁ K₂‖ < ε := by
    intro y hy hVy
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      lyapunovPredatorFree_bounds hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ hy
    have hm1 : m ≤ Γ₁ * m₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hm2 : m ≤ Γ₂ * m₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hm3 : m ≤ ε' := min_le_right _ _
    have hl₁ : lyapunovIntegral id K₁ (y 0) < m₁ :=
      lt_of_mul_lt_mul_left (h3.trans_lt (hVy.trans_le hm1)) hΓ₁.le
    have hl₂ : lyapunovIntegral id K₂ (y 1) < m₂ :=
      lt_of_mul_lt_mul_left (h4.trans_lt (hVy.trans_le hm2)) hΓ₂.le
    have hy0 : |y 0 - K₁| < ε' := abs_sub_lt_of_lyapunovIntegral_lt li_hc li_hp li_hm hK₁ hε'
      hε'₁ (hy 0) (hl₁.trans_le (min_le_left _ _)) (hl₁.trans_le (min_le_right _ _))
    have hy1 : |y 1 - K₂| < ε' := abs_sub_lt_of_lyapunovIntegral_lt li_hc li_hp li_hm hK₂ hε'
      hε'₂ (hy 1) (hl₂.trans_le (min_le_left _ _)) (hl₂.trans_le (min_le_right _ _))
    have hy2 : |y 2| < ε' := by
      rw [abs_of_pos (hy 2)]
      linarith
    rw [pi_norm_lt_iff hε]
    intro i
    fin_cases i
    · change ‖y 0 - K₁‖ < ε
      rw [Real.norm_eq_abs]
      linarith
    · change ‖y 1 - K₂‖ < ε
      rw [Real.norm_eq_abs]
      linarith
    · change ‖y 2 - 0‖ < ε
      rw [sub_zero, Real.norm_eq_abs]
      linarith
  -- `V` is small near `E_uv`
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1 (li_hasDerivAt hK₁ hK₁).continuousAt
    (m / (3 * Γ₁)) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.continuousAt_iff.1 (li_hasDerivAt hK₂ hK₂).continuousAt
    (m / (3 * Γ₂)) (by positivity)
  refine ⟨min (min δ₁ δ₂) (m / 3), by positivity, fun x hx hx0 hδ t ht => ?_⟩
  have hx0' : ∀ i, 0 < x 0 i := hx0
  have hc : ∀ i, |x 0 i - predatorFreeEquilibrium K₁ K₂ i| < min (min δ₁ δ₂) (m / 3) :=
    fun i => (norm_le_pi_norm (x 0 - predatorFreeEquilibrium K₁ K₂) i).trans_lt hδ
  have hc0 : |x 0 0 - K₁| < δ₁ :=
    (hc 0).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hc1 : |x 0 1 - K₂| < δ₂ :=
    (hc 1).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hc2 : |x 0 2 - 0| < m / 3 := (hc 2).trans_le (min_le_right _ _)
  have hv0 := hδ₁' (x := x 0 0) (by rwa [Real.dist_eq])
  have hv1 := hδ₂' (x := x 0 1) (by rwa [Real.dist_eq])
  rw [lyapunovIntegral_self, Real.dist_eq, sub_zero] at hv0 hv1
  have hVx0 : lyapunovPredatorFree K₁ K₂ β₁ β₂ γ₁ h₁ γ₂ h₂ (x 0) < m := by
    have e1 : Γ₁ * (m / (3 * Γ₁)) = m / 3 := by
      field_simp
    have e2 : Γ₂ * (m / (3 * Γ₂)) = m / 3 := by
      field_simp
    have i1 : Γ₁ * lyapunovIntegral id K₁ (x 0 0) < m / 3 := by
      rw [← e1]
      exact mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt hv0) hΓ₁
    have i2 : Γ₂ * lyapunovIntegral id K₂ (x 0 1) < m / 3 := by
      rw [← e2]
      exact mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt hv1) hΓ₂
    have i3 : x 0 2 < m / 3 := by
      rw [sub_zero] at hc2
      exact (le_abs_self _).trans_lt hc2
    simp only [lyapunovPredatorFree]
    linarith
  have hanti := lyapunovPredatorFree_antitoneOn hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ hθL hx hx0'
  exact hclose (x t) (forwardSolution_pos hγ₁ hh₁ hγ₂ hh₂ hx hx0' ht)
    ((hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht).trans_lt hVx0)

end PredatorFree

/-- **Holling type II apparent competition: extinction of the predator.** Let
$K_1, K_2, \beta_1, \beta_2, \gamma_1, \gamma_2$ be positive and $h_1, h_2 \ge 0$, let
$f_i(s) = \gamma_i s / (1 + \gamma_i h_i s)$ and $L = \beta_1 f_1(K_1) + \beta_2 f_2(K_2)$, and
suppose $\theta \ge L$. The predator-free state $E_{uv} = (K_1, K_2, 0)$ is globally
asymptotically stable for the apparent-competition model with responses $f_1, f_2$, relative to
the open positive orthant: it is Lyapunov stable for forward solutions with positive initial
densities, in the maximum norm, and every such solution tends to it.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Theorem 2.2 (iv), p. 6, proved as Lemma 5.2,
p. 22)][lou2025apparent], which states it for $h_1, h_2 > 0$, and as Theorem 2.1 (iii) for
$h_1 = h_2 = 0$; the case of one zero and one positive handling time is derived here. -/
theorem hollingII_isGloballyAsymptoticallyStableOn_predatorFree
    {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂)
    (hθL : β₁ * hollingII γ₁ h₁ K₁ + β₂ * hollingII γ₂ h₂ K₂ ≤ θ) :
    IsGloballyAsymptoticallyStableOn K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)
      {x | ∀ i, 0 < x i} (predatorFreeEquilibrium K₁ K₂) :=
  ⟨stable_predatorFree hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ hθL,
    fun _ hx h0 => tendsto_predatorFree hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ hθL hx h0⟩

-- The Holling type I response is the Holling type II response with zero handling time.
private theorem hollingI_eq_hollingII_zero (α : ℝ) : hollingI α = hollingII α 0 := by
  funext s
  simp [hollingI, hollingII]

/-- **Holling type I apparent competition: extinction of the predator.** Let
$K_1, K_2, \beta_1, \beta_2, \alpha_1, \alpha_2$ be positive, let $f_i(s) = \alpha_i s$ and
$L = \beta_1 \alpha_1 K_1 + \beta_2 \alpha_2 K_2$, and suppose $\theta \ge L$. The predator-free
state $E_{uv} = (K_1, K_2, 0)$ is globally asymptotically stable for the apparent-competition
model with responses $f_1, f_2$, relative to the open positive orthant: it is Lyapunov stable for
forward solutions with positive initial densities, in the maximum norm, and every such solution
tends to it.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Theorem 2.1 (iii), p. 6, proved as Lemma 5.2,
p. 22)][lou2025apparent]. -/
theorem hollingI_isGloballyAsymptoticallyStableOn_predatorFree {K₁ K₂ β₁ β₂ θ α₁ α₂ : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hθL : β₁ * hollingI α₁ K₁ + β₂ * hollingI α₂ K₂ ≤ θ) :
    IsGloballyAsymptoticallyStableOn K₁ K₂ β₁ β₂ θ (hollingI α₁) (hollingI α₂)
      {x | ∀ i, 0 < x i} (predatorFreeEquilibrium K₁ K₂) := by
  rw [hollingI_eq_hollingII_zero α₁, hollingI_eq_hollingII_zero α₂] at hθL ⊢
  exact hollingII_isGloballyAsymptoticallyStableOn_predatorFree hK₁ hK₂ hβ₁ hβ₂ hα₁ le_rfl hα₂
    le_rfl hθL


/-! ### Global stability of a coexistence equilibrium -/

section Coexistence

open MathlibExt.Analysis.ODE.BarrierDissipation MathlibExt.Analysis.ODE.LyapunovIntegral

-- The prey part of the orbital derivative of the Lyapunov function of an equilibrium with prey
-- density `a` and predator density `c` (the computation in the source's Lemma 5.6).
private theorem prey_lyapunov_identity {K β γ h a c u w : ℝ} (hK : K ≠ 0) (hγ : γ ≠ 0)
    (hu : u ≠ 0) (hBa : 1 + γ * h * a ≠ 0) (hBu : 1 + γ * h * u ≠ 0)
    (hc : c * γ = (1 - a / K) * (1 + γ * h * a)) :
    β / (1 + γ * h * a) * ((1 - a / u) * (u * (1 - u / K) - w * hollingII γ h u)) +
        (w - c) * (β * (hollingII γ h u - hollingII γ h a)) =
      -(β / (1 + γ * h * a) * (1 + γ * h * (a + u - K)) * (u - a) ^ 2 /
        (K * (1 + γ * h * u))) := by
  have hc' : c = (1 - a / K) * (1 + γ * h * a) / γ := by
    rw [eq_div_iff hγ]
    exact hc
  subst hc'
  unfold hollingII
  generalize hA : 1 + γ * h * a = A at hBa ⊢
  generalize hB : 1 + γ * h * u = B at hBu ⊢
  field_simp
  subst hA hB
  ring

-- The Lyapunov function `Γ₁ g(u*, u) + Γ₂ g(v*, v) + g(w*, w)` of a coexistence equilibrium
-- `e = (u*, v*, w*)`, with `Γ₁ = β₁ / (1 + γ₁ h₁ u*)` and `Γ₂ = β₂ / (1 + γ₂ h₂ v*)`.
private noncomputable def lyapunovCoexistence (β₁ β₂ γ₁ h₁ γ₂ h₂ : ℝ) (e y : Fin 3 → ℝ) : ℝ :=
  β₁ / (1 + γ₁ * h₁ * e 0) * lyapunovIntegral id (e 0) (y 0) +
    β₂ / (1 + γ₂ * h₂ * e 1) * lyapunovIntegral id (e 1) (y 1) +
    lyapunovIntegral id (e 2) (y 2)

-- Along a forward solution with positive densities, the orbital derivative of the Lyapunov
-- function of a coexistence equilibrium `e = (a, b, c)`.
private theorem exists_hasDerivAt_lyapunovCoexistence {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂)
    {e : Fin 3 → ℝ} (he : ∀ i, 0 < e i)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0) {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x)
    (h0 : ∀ i, 0 < x 0 i) {t : ℝ} (ht : 0 ≤ t) :
    ∃ V' : ℝ, HasDerivAt (fun s => lyapunovCoexistence β₁ β₂ γ₁ h₁ γ₂ h₂ e (x s)) V' t ∧
      V' = -(β₁ / (1 + γ₁ * h₁ * e 0) * (1 + γ₁ * h₁ * (e 0 + x t 0 - K₁)) *
          (x t 0 - e 0) ^ 2 / (K₁ * (1 + γ₁ * h₁ * x t 0))) -
        β₂ / (1 + γ₂ * h₂ * e 1) * (1 + γ₂ * h₂ * (e 1 + x t 1 - K₂)) * (x t 1 - e 1) ^ 2 /
          (K₂ * (1 + γ₂ * h₂ * x t 1)) := by
  have hpos := forwardSolution_pos hγ₁ hh₁ hγ₂ hh₂ hx h0 ht
  obtain ⟨he1γ, he2γ, hθe⟩ := coexistence_facts hγ₁ hh₁ hγ₂ hh₂ he hfe
  have d0 := (li_hasDerivAt (he 0) (hpos 0)).comp t (hasDerivAt_component hx ht 0)
  have d1 := (li_hasDerivAt (he 1) (hpos 1)).comp t (hasDerivAt_component hx ht 1)
  have d2 := (li_hasDerivAt (he 2) (hpos 2)).comp t (hasDerivAt_component hx ht 2)
  refine ⟨_, ((d0.const_mul (β₁ / (1 + γ₁ * h₁ * e 0))).add
    (d1.const_mul (β₂ / (1 + γ₂ * h₂ * e 1)))).add d2, ?_⟩
  rw [field_apply_zero, field_apply_one, field_apply_two]
  have p1 := prey_lyapunov_identity (β := β₁) (w := x t 2) hK₁.ne' hγ₁.ne' (hpos 0).ne'
    (one_add_pos hγ₁ hh₁ (he 0).le).ne' (one_add_pos hγ₁ hh₁ (hpos 0).le).ne' he1γ
  have p2 := prey_lyapunov_identity (β := β₂) (w := x t 2) hK₂.ne' hγ₂.ne' (hpos 1).ne'
    (one_add_pos hγ₂ hh₂ (he 1).le).ne' (one_add_pos hγ₂ hh₂ (hpos 1).le).ne' he2γ
  have hw : (1 - e 2 / x t 2) * (x t 2 * (β₁ * hollingII γ₁ h₁ (x t 0) +
      β₂ * hollingII γ₂ h₂ (x t 1) - θ)) =
      (x t 2 - e 2) * (β₁ * (hollingII γ₁ h₁ (x t 0) - hollingII γ₁ h₁ (e 0))) +
        (x t 2 - e 2) * (β₂ * (hollingII γ₂ h₂ (x t 1) - hollingII γ₂ h₂ (e 1))) := by
    rw [← hθe]
    have := (hpos 2).ne'
    field_simp
    ring
  linear_combination p1 + p2 + hw

-- The orbital derivative is nonpositive when `1 + γᵢ hᵢ (eᵢ - Kᵢ) ≥ 0`.
private theorem coexistence_rate_nonneg {K γ h a u : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hh : 0 ≤ h)
    (hu : 0 < u) (hΛ : 0 ≤ 1 + γ * h * (a - K)) :
    0 ≤ (1 + γ * h * (a + u - K)) / (K * (1 + γ * h * u)) := by
  have h1 : 0 ≤ 1 + γ * h * (a + u - K) := by
    have : 0 ≤ γ * h * u := mul_nonneg (mul_nonneg hγ.le hh) hu.le
    nlinarith
  exact div_nonneg h1 (mul_pos hK (one_add_pos hγ hh hu.le)).le

private theorem lyapunovCoexistence_antitoneOn {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁)
    (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂) {e : Fin 3 → ℝ} (he : ∀ i, 0 < e i)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0)
    (hΛ₁ : 0 ≤ 1 + γ₁ * h₁ * (e 0 - K₁)) (hΛ₂ : 0 ≤ 1 + γ₂ * h₂ * (e 1 - K₂))
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x)
    (h0 : ∀ i, 0 < x 0 i) :
    AntitoneOn (fun s => lyapunovCoexistence β₁ β₂ γ₁ h₁ γ₂ h₂ e (x s)) (Set.Ici 0) := by
  choose V' hV' hV'eq using fun t (ht : 0 ≤ t) =>
    exists_hasDerivAt_lyapunovCoexistence hK₁ hK₂ hγ₁ hh₁ hγ₂ hh₂ he hfe hx h0 ht
  intro s hs t _ hst
  have := le_sub_of_deriv_le (c := 0) (w := fun τ => if h : 0 ≤ τ then V' τ h else 0) hs hst
    (fun τ hτ => by simpa [hτ] using (hV' τ hτ).hasDerivWithinAt) (fun τ hτ => by
      have hτ0 : 0 ≤ τ := le_trans hs hτ.1
      simp only [hτ0, dite_true]
      rw [hV'eq τ hτ0]
      have hpos := forwardSolution_pos hγ₁ hh₁ hγ₂ hh₂ hx h0 hτ0
      have r1 := coexistence_rate_nonneg hK₁ hγ₁ hh₁ (hpos 0) hΛ₁
      have r2 := coexistence_rate_nonneg hK₂ hγ₂ hh₂ (hpos 1) hΛ₂
      have g1 : 0 < β₁ / (1 + γ₁ * h₁ * e 0) := div_pos hβ₁ (one_add_pos hγ₁ hh₁ (he 0).le)
      have g2 : 0 < β₂ / (1 + γ₂ * h₂ * e 1) := div_pos hβ₂ (one_add_pos hγ₂ hh₂ (he 1).le)
      have e1 : β₁ / (1 + γ₁ * h₁ * e 0) * (1 + γ₁ * h₁ * (e 0 + x τ 0 - K₁)) *
          (x τ 0 - e 0) ^ 2 / (K₁ * (1 + γ₁ * h₁ * x τ 0)) =
          β₁ / (1 + γ₁ * h₁ * e 0) * (x τ 0 - e 0) ^ 2 *
            ((1 + γ₁ * h₁ * (e 0 + x τ 0 - K₁)) / (K₁ * (1 + γ₁ * h₁ * x τ 0))) := by ring
      have e2 : β₂ / (1 + γ₂ * h₂ * e 1) * (1 + γ₂ * h₂ * (e 1 + x τ 1 - K₂)) *
          (x τ 1 - e 1) ^ 2 / (K₂ * (1 + γ₂ * h₂ * x τ 1)) =
          β₂ / (1 + γ₂ * h₂ * e 1) * (x τ 1 - e 1) ^ 2 *
            ((1 + γ₂ * h₂ * (e 1 + x τ 1 - K₂)) / (K₂ * (1 + γ₂ * h₂ * x τ 1))) := by ring
      rw [e1, e2]
      have := mul_nonneg (mul_nonneg g1.le (sq_nonneg (x τ 0 - e 0))) r1
      have := mul_nonneg (mul_nonneg g2.le (sq_nonneg (x τ 1 - e 1))) r2
      linarith)
  linarith

-- Bounds along a forward solution with positive initial densities, from the Lyapunov function of
-- a coexistence equilibrium: the prey densities are bounded above and away from `0`, and the
-- predator density is bounded above.
private theorem coexistence_bounds {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂)
    (hh₂ : 0 ≤ h₂) {e : Fin 3 → ℝ} (he : ∀ i, 0 < e i)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0)
    (hΛ₁ : 0 ≤ 1 + γ₁ * h₁ * (e 0 - K₁)) (hΛ₂ : 0 ≤ 1 + γ₂ * h₂ * (e 1 - K₂))
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x)
    (h0 : ∀ i, 0 < x 0 i) :
    ∃ B₁ B₂ W umin vmin : ℝ, 0 < W ∧ 0 < umin ∧ 0 < vmin ∧ ∀ t, 0 ≤ t →
      x t 0 ≤ B₁ ∧ x t 1 ≤ B₂ ∧ x t 2 ≤ W ∧ umin ≤ x t 0 ∧ vmin ≤ x t 1 := by
  have hpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i := fun t ht =>
    forwardSolution_pos hγ₁ hh₁ hγ₂ hh₂ hx h0 ht
  have hanti := lyapunovCoexistence_antitoneOn hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ he hfe hΛ₁ hΛ₂
    hx h0
  set V : ℝ → ℝ := fun s => lyapunovCoexistence β₁ β₂ γ₁ h₁ γ₂ h₂ e (x s) with hV
  set Γ₁ := β₁ / (1 + γ₁ * h₁ * e 0) with hΓ₁def
  set Γ₂ := β₂ / (1 + γ₂ * h₂ * e 1) with hΓ₂def
  have hΓ₁ : 0 < Γ₁ := div_pos hβ₁ (one_add_pos hγ₁ hh₁ (he 0).le)
  have hΓ₂ : 0 < Γ₂ := div_pos hβ₂ (one_add_pos hγ₂ hh₂ (he 1).le)
  have hterms : ∀ t, 0 ≤ t → 0 ≤ Γ₁ * lyapunovIntegral id (e 0) (x t 0) ∧
      0 ≤ Γ₂ * lyapunovIntegral id (e 1) (x t 1) ∧
      0 ≤ lyapunovIntegral id (e 2) (x t 2) ∧
      Γ₁ * lyapunovIntegral id (e 0) (x t 0) + Γ₂ * lyapunovIntegral id (e 1) (x t 1) +
        lyapunovIntegral id (e 2) (x t 2) ≤ V 0 := fun t ht =>
    ⟨mul_nonneg hΓ₁.le (li_nonneg (he 0) (hpos t ht 0)),
      mul_nonneg hΓ₂.le (li_nonneg (he 1) (hpos t ht 1)), li_nonneg (he 2) (hpos t ht 2),
      hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht⟩
  refine ⟨max (x 0 0) K₁, max (x 0 1) K₂, 2 * (V 0 + e 2 * Real.log 2),
    e 0 * Real.exp (-(V 0 / Γ₁ + e 0) / e 0), e 1 * Real.exp (-(V 0 / Γ₂ + e 1) / e 1), ?_,
    mul_pos (he 0) (Real.exp_pos _), mul_pos (he 1) (Real.exp_pos _),
    fun t ht => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨h1, h2, -, h4⟩ := hterms 0 le_rfl
    have h5 := li_lower (he 2) (hpos 0 le_rfl 2)
    have h6 := hpos 0 le_rfl 2
    linarith
  · exact prey_le_max (g := fun t => x t 2) (d := fun t => hollingII γ₁ h₁ (x t 0)) hK₁
      (fun t ht => hasDerivAt_component hx ht 0) rfl (fun t ht => hpos t ht 0)
      (fun t ht => mul_nonneg (hpos t ht 2).le (hollingII_nonneg hγ₁ hh₁ (hpos t ht 0).le)) t ht
  · exact prey_le_max (g := fun t => x t 2) (d := fun t => hollingII γ₂ h₂ (x t 1)) hK₂
      (fun t ht => hasDerivAt_component hx ht 1) rfl (fun t ht => hpos t ht 1)
      (fun t ht => mul_nonneg (hpos t ht 2).le (hollingII_nonneg hγ₂ hh₂ (hpos t ht 1).le)) t ht
  · obtain ⟨h1, h2, -, h4⟩ := hterms t ht
    have h5 := li_lower (he 2) (hpos t ht 2)
    linarith
  · refine le_of_li_le (he 0) (hpos t ht 0) ?_
    rw [le_div_iff₀ hΓ₁, mul_comm]
    obtain ⟨-, h2, h3, h4⟩ := hterms t ht
    linarith
  · refine le_of_li_le (he 1) (hpos t ht 1) ?_
    rw [le_div_iff₀ hΓ₂, mul_comm]
    obtain ⟨h1, -, h3, h4⟩ := hterms t ht
    linarith

-- The prey component of the field along a solution is Lipschitz in time on `[0, ∞)` when the
-- densities and their derivatives are bounded.
private theorem lipschitzOnWith_prey_rate {K γ h B W M₁ M₃ : ℝ} {u w u' w' : ℝ → ℝ}
    (hK : 0 < K) (hγ : 0 < γ) (hh : 0 ≤ h) (hu : ∀ t, 0 ≤ t → HasDerivAt u (u' t) t)
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (w' t) t) (hM₁ : ∀ t, 0 ≤ t → |u' t| ≤ M₁)
    (hM₃ : ∀ t, 0 ≤ t → |w' t| ≤ M₃) (hupos : ∀ t, 0 ≤ t → 0 < u t)
    (huB : ∀ t, 0 ≤ t → u t ≤ B) (hwpos : ∀ t, 0 ≤ t → 0 < w t) (hwW : ∀ t, 0 ≤ t → w t ≤ W) :
    LipschitzOnWith (Real.toNNReal ((1 + 2 * B / K) * M₁ + γ * B * M₃ + W * γ * M₁))
      (fun t => u t * (1 - u t / K) - w t * hollingII γ h (u t)) (Set.Ici 0) := by
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0 le_rfl)
  have hM₃0 : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃ 0 le_rfl)
  have hB : 0 < B := (hupos 0 le_rfl).trans_le (huB 0 le_rfl)
  have hW : 0 < W := (hwpos 0 le_rfl).trans_le (hwW 0 le_rfl)
  have hL : 0 ≤ (1 + 2 * B / K) * M₁ + γ * B * M₃ + W * γ * M₁ := by positivity
  refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
  rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]
  have ht' : 0 ≤ t := ht
  have hs' : 0 ≤ s := hs
  have du := abs_sub_le_of_deriv hu hM₁ hs' ht'
  have dw := abs_sub_le_of_deriv hw hM₃ hs' ht'
  have hut := hupos t ht'
  have hus := hupos s hs'
  have hws := hwpos s hs'
  have e1 : u t * (1 - u t / K) - w t * hollingII γ h (u t) -
      (u s * (1 - u s / K) - w s * hollingII γ h (u s)) =
      (u t - u s) * (1 - (u t + u s) / K) - (w t - w s) * hollingII γ h (u t) -
        w s * (hollingII γ h (u t) - hollingII γ h (u s)) := by
    field_simp
    ring
  rw [e1]
  have a1 : |1 - (u t + u s) / K| ≤ 1 + 2 * B / K := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_of_nonneg (div_nonneg (by linarith) hK.le)]
    have : (u t + u s) / K ≤ 2 * B / K :=
      div_le_div_of_nonneg_right (by linarith [huB t ht', huB s hs']) hK.le
    linarith
  have a2 : |hollingII γ h (u t)| ≤ γ * B := by
    rw [abs_of_nonneg (hollingII_nonneg hγ hh hut.le)]
    exact (hollingII_le_mul hγ hh hut.le).trans (mul_le_mul_of_nonneg_left (huB t ht') hγ.le)
  have a3 := abs_hollingII_sub_le hγ hh hut.le hus.le
  have t1 : |(u t - u s) * (1 - (u t + u s) / K)| ≤ (1 + 2 * B / K) * M₁ * |t - s| := by
    rw [abs_mul]
    calc |u t - u s| * |1 - (u t + u s) / K| ≤ (M₁ * |t - s|) * (1 + 2 * B / K) :=
          mul_le_mul du a1 (abs_nonneg _) (by positivity)
      _ = (1 + 2 * B / K) * M₁ * |t - s| := by ring
  have t2 : |(w t - w s) * hollingII γ h (u t)| ≤ γ * B * M₃ * |t - s| := by
    rw [abs_mul]
    calc |w t - w s| * |hollingII γ h (u t)| ≤ (M₃ * |t - s|) * (γ * B) :=
          mul_le_mul dw a2 (abs_nonneg _) (by positivity)
      _ = γ * B * M₃ * |t - s| := by ring
  have t3 : |w s * (hollingII γ h (u t) - hollingII γ h (u s))| ≤ W * γ * M₁ * |t - s| := by
    rw [abs_mul, abs_of_pos hws]
    calc w s * |hollingII γ h (u t) - hollingII γ h (u s)| ≤ W * (γ * |u t - u s|) :=
          mul_le_mul (hwW s hs') a3 (abs_nonneg _) hW.le
      _ ≤ W * (γ * (M₁ * |t - s|)) := by gcongr
      _ = W * γ * M₁ * |t - s| := by ring
  have i1 := abs_sub ((u t - u s) * (1 - (u t + u s) / K) - (w t - w s) * hollingII γ h (u t))
    (w s * (hollingII γ h (u t) - hollingII γ h (u s)))
  have i2 := abs_sub ((u t - u s) * (1 - (u t + u s) / K)) ((w t - w s) * hollingII γ h (u t))
  nlinarith

-- If the prey density tends to `a > 0` and its rate of change tends to `0`, the predator density
-- tends to the predator density `c` of the equilibrium.
private theorem tendsto_predator_of_prey {K γ h a c : ℝ} {u w : ℝ → ℝ} (hγ : 0 < γ)
    (hh : 0 ≤ h) (ha : 0 < a) (hc : c * γ = (1 - a / K) * (1 + γ * h * a))
    (hupos : ∀ t, 0 ≤ t → 0 < u t) (hu : Tendsto u atTop (𝓝 a))
    (hd : Tendsto (fun t => u t * (1 - u t / K) - w t * hollingII γ h (u t)) atTop (𝓝 0)) :
    Tendsto w atTop (𝓝 c) := by
  have hfa : 0 < hollingII γ h a := by
    unfold hollingII
    have := one_add_pos hγ hh ha.le
    positivity
  have hlimf := (continuousAt_hollingII hγ hh ha.le).tendsto.comp hu
  have hq := ((hu.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hu.div_const K))).sub hd).div
    hlimf hfa.ne'
  have hval : (a * (1 - a / K) - 0) / hollingII γ h a = c := by
    have hA := one_add_pos hγ hh ha.le
    rw [sub_zero, div_eq_iff hfa.ne', hollingII, mul_div_assoc', eq_div_iff hA.ne']
    calc a * (1 - a / K) * (1 + γ * h * a) = a * ((1 - a / K) * (1 + γ * h * a)) := by ring
      _ = a * (c * γ) := by rw [hc]
      _ = c * (γ * a) := by ring
  rw [hval] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hft : 0 < hollingII γ h (u t) := by
    unfold hollingII
    have := one_add_pos hγ hh (hupos t ht).le
    have := hupos t ht
    positivity
  change (u t * (1 - u t / K) - (u t * (1 - u t / K) - w t * hollingII γ h (u t))) /
    hollingII γ h (u t) = w t
  rw [sub_sub_cancel, mul_div_assoc, div_self hft.ne', mul_one]

-- Every forward solution with positive initial densities tends to a coexistence equilibrium `e`
-- when `1 + γᵢ hᵢ (eᵢ - Kᵢ) ≥ 0`.
private theorem tendsto_coexistence {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂)
    (hh₂ : 0 ≤ h₂) {e : Fin 3 → ℝ} (he : ∀ i, 0 < e i)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0)
    (hΛ₁ : 0 ≤ 1 + γ₁ * h₁ * (e 0 - K₁)) (hΛ₂ : 0 ≤ 1 + γ₂ * h₂ * (e 1 - K₂))
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x)
    (h0 : ∀ i, 0 < x 0 i) : Tendsto x atTop (𝓝 e) := by
  set F := field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) with hF
  set V : ℝ → ℝ := fun s => lyapunovCoexistence β₁ β₂ γ₁ h₁ γ₂ h₂ e (x s) with hV
  have hpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i := fun t ht =>
    forwardSolution_pos hγ₁ hh₁ hγ₂ hh₂ hx h0 ht
  obtain ⟨he1γ, -, -⟩ := coexistence_facts hγ₁ hh₁ hγ₂ hh₂ he hfe
  obtain ⟨B₁, B₂, W, umin, vmin, hW, humin, hvmin, hb⟩ :=
    coexistence_bounds hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ he hfe hΛ₁ hΛ₂ hx h0
  have hB₁ : 0 < B₁ := (hpos 0 le_rfl 0).trans_le (hb 0 le_rfl).1
  have hB₂ : 0 < B₂ := (hpos 0 le_rfl 1).trans_le (hb 0 le_rfl).2.1
  choose V' hV' hV'eq using fun t (ht : 0 ≤ t) =>
    exists_hasDerivAt_lyapunovCoexistence hK₁ hK₂ hγ₁ hh₁ hγ₂ hh₂ he hfe hx h0 ht
  set W' : ℝ → ℝ := fun τ => if h : 0 ≤ τ then V' τ h else 0 with hW'
  have hVd : ∀ τ, 0 ≤ τ → HasDerivWithinAt V (W' τ) (Set.Ici 0) τ := fun τ hτ => by
    simpa [hW', hτ] using (hV' τ hτ).hasDerivWithinAt
  set Γ₁ := β₁ / (1 + γ₁ * h₁ * e 0) with hΓ₁def
  set Γ₂ := β₂ / (1 + γ₂ * h₂ * e 1) with hΓ₂def
  have hΓ₁ : 0 < Γ₁ := div_pos hβ₁ (one_add_pos hγ₁ hh₁ (he 0).le)
  have hΓ₂ : 0 < Γ₂ := div_pos hβ₂ (one_add_pos hγ₂ hh₂ (he 1).le)
  have hV0 : ∀ t, 0 ≤ t → 0 ≤ V t := fun t ht => by
    have h1 := mul_nonneg hΓ₁.le (li_nonneg (he 0) (hpos t ht 0))
    have h2 := mul_nonneg hΓ₂.le (li_nonneg (he 1) (hpos t ht 1))
    have h3 := li_nonneg (he 2) (hpos t ht 2)
    simp only [hV, lyapunovCoexistence]
    linarith
  -- uniform lower bounds for the dissipation rates
  set κ₁ := (1 + γ₁ * h₁ * (e 0 - K₁) + γ₁ * h₁ * umin) / (K₁ * (1 + γ₁ * h₁ * B₁))
  set κ₂ := (1 + γ₂ * h₂ * (e 1 - K₂) + γ₂ * h₂ * vmin) / (K₂ * (1 + γ₂ * h₂ * B₂))
  have hκ₁ : 0 < κ₁ := by
    refine div_pos ?_ (mul_pos hK₁ (one_add_pos hγ₁ hh₁ hB₁.le))
    rcases hh₁.eq_or_lt with h | h
    · rw [← h]
      simp
    · have := mul_pos (mul_pos hγ₁ h) humin
      linarith
  have hκ₂ : 0 < κ₂ := by
    refine div_pos ?_ (mul_pos hK₂ (one_add_pos hγ₂ hh₂ hB₂.le))
    rcases hh₂.eq_or_lt with h | h
    · rw [← h]
      simp
    · have := mul_pos (mul_pos hγ₂ h) hvmin
      linarith
  have hrate : ∀ {K γ h a y m B : ℝ}, 0 < K → 0 < γ → 0 ≤ h → 0 < m → m ≤ y → y ≤ B →
      0 ≤ 1 + γ * h * (a - K) →
      (1 + γ * h * (a - K) + γ * h * m) / (K * (1 + γ * h * B)) ≤
        (1 + γ * h * (a + y - K)) / (K * (1 + γ * h * y)) := by
    intro K γ h a y m B hK hγ hh hm hmy hyB hΛ
    have hc := mul_nonneg hγ.le hh
    have hnum : 1 + γ * h * (a - K) + γ * h * m ≤ 1 + γ * h * (a + y - K) := by
      nlinarith [mul_le_mul_of_nonneg_left hmy hc]
    have hnum0 : 0 ≤ 1 + γ * h * (a - K) + γ * h * m := by
      nlinarith [mul_nonneg hc hm.le]
    have hden : K * (1 + γ * h * y) ≤ K * (1 + γ * h * B) := by
      have := mul_le_mul_of_nonneg_left hyB hc
      exact mul_le_mul_of_nonneg_left (by linarith) hK.le
    exact div_le_div₀ (hnum0.trans hnum) hnum
      (mul_pos hK (one_add_pos hγ hh (hm.le.trans hmy))) hden
  have hW'le : ∀ τ, 0 ≤ τ →
      W' τ ≤ -(Γ₁ * κ₁ * (x τ 0 - e 0) ^ 2) - Γ₂ * κ₂ * (x τ 1 - e 1) ^ 2 := fun τ hτ => by
    have heq : W' τ = V' τ hτ := by simp [hW', hτ]
    rw [heq, hV'eq τ hτ]
    obtain ⟨hu1, hv1, -, hu2, hv2⟩ := hb τ hτ
    have r1 := hrate hK₁ hγ₁ hh₁ humin hu2 hu1 hΛ₁
    have r2 := hrate hK₂ hγ₂ hh₂ hvmin hv2 hv1 hΛ₂
    have e1 : β₁ / (1 + γ₁ * h₁ * e 0) * (1 + γ₁ * h₁ * (e 0 + x τ 0 - K₁)) *
        (x τ 0 - e 0) ^ 2 / (K₁ * (1 + γ₁ * h₁ * x τ 0)) = Γ₁ * (x τ 0 - e 0) ^ 2 *
          ((1 + γ₁ * h₁ * (e 0 + x τ 0 - K₁)) / (K₁ * (1 + γ₁ * h₁ * x τ 0))) := by ring
    have e2 : β₂ / (1 + γ₂ * h₂ * e 1) * (1 + γ₂ * h₂ * (e 1 + x τ 1 - K₂)) *
        (x τ 1 - e 1) ^ 2 / (K₂ * (1 + γ₂ * h₂ * x τ 1)) = Γ₂ * (x τ 1 - e 1) ^ 2 *
          ((1 + γ₂ * h₂ * (e 1 + x τ 1 - K₂)) / (K₂ * (1 + γ₂ * h₂ * x τ 1))) := by ring
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left r1 (mul_nonneg hΓ₁.le (sq_nonneg (x τ 0 - e 0)))
    have := mul_le_mul_of_nonneg_left r2 (mul_nonneg hΓ₂.le (sq_nonneg (x τ 1 - e 1)))
    nlinarith
  -- derivative bounds
  have hM₁ : ∀ t, 0 ≤ t → |F (x t) 0| ≤ B₁ + B₁ ^ 2 / K₁ + W * (γ₁ * B₁) := fun t ht => by
    rw [hF, field_apply_zero]
    exact abs_prey_rate_le hK₁ hγ₁ hh₁ (hpos t ht 0) (hb t ht).1 (hpos t ht 2) (hb t ht).2.2.1
  have hM₂ : ∀ t, 0 ≤ t → |F (x t) 1| ≤ B₂ + B₂ ^ 2 / K₂ + W * (γ₂ * B₂) := fun t ht => by
    rw [hF, field_apply_one]
    exact abs_prey_rate_le hK₂ hγ₂ hh₂ (hpos t ht 1) (hb t ht).2.1 (hpos t ht 2) (hb t ht).2.2.1
  have hM₃ : ∀ t, 0 ≤ t → |F (x t) 2| ≤ W * (β₁ * (γ₁ * B₁) + β₂ * (γ₂ * B₂) + |θ|) :=
    fun t ht => by
    rw [hF, field_apply_two]
    exact abs_predator_rate_le hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ (hpos t ht 0) (hb t ht).1 (hpos t ht 1)
      (hb t ht).2.1 (hpos t ht 2) (hb t ht).2.2.1
  -- the prey densities converge
  have hlim₀ : Tendsto (fun t => x t 0) atTop (𝓝 (e 0)) :=
    tendsto_of_sq_dissipation (k := Γ₁ * κ₁) (mul_pos hΓ₁ hκ₁) hVd hV0 (fun τ hτ => by
      have h1 := hW'le τ hτ
      have h2 : 0 ≤ Γ₂ * κ₂ * (x τ 1 - e 1) ^ 2 :=
        mul_nonneg (mul_pos hΓ₂ hκ₂).le (sq_nonneg _)
      linarith) (fun τ hτ => hasDerivAt_component hx hτ 0) hM₁
  have hlim₁ : Tendsto (fun t => x t 1) atTop (𝓝 (e 1)) :=
    tendsto_of_sq_dissipation (k := Γ₂ * κ₂) (mul_pos hΓ₂ hκ₂) hVd hV0 (fun τ hτ => by
      have h1 := hW'le τ hτ
      have h2 : 0 ≤ Γ₁ * κ₁ * (x τ 0 - e 0) ^ 2 :=
        mul_nonneg (mul_pos hΓ₁ hκ₁).le (sq_nonneg _)
      linarith) (fun τ hτ => hasDerivAt_component hx hτ 1) hM₂
  -- Barbălat's lemma for the first prey, then the predator density converges
  have hlip := lipschitzOnWith_prey_rate (γ := γ₁) (h := h₁) (u := fun t => x t 0)
    (w := fun t => x t 2) hK₁ hγ₁ hh₁ (fun t ht => hasDerivAt_component hx ht 0)
    (fun t ht => hasDerivAt_component hx ht 2) hM₁ hM₃ (fun t ht => hpos t ht 0)
    (fun t ht => (hb t ht).1) (fun t ht => hpos t ht 2) (fun t ht => (hb t ht).2.2.1)
  have hd₀ : Tendsto (fun t => x t 0 * (1 - x t 0 / K₁) - x t 2 * hollingII γ₁ h₁ (x t 0))
      atTop (𝓝 0) :=
    MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_lipschitzOnWith hlim₀
      (fun t ht => by simpa [hF, field_apply_zero] using hasDerivAt_component hx ht 0) hlip
  have hlim₂ : Tendsto (fun t => x t 2) atTop (𝓝 (e 2)) :=
    tendsto_predator_of_prey hγ₁ hh₁ (he 0) he1γ (fun t ht => hpos t ht 0) hlim₀ hd₀
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · exact hlim₀
  · exact hlim₁
  · exact hlim₂

-- A coexistence equilibrium `e` with `1 + γᵢ hᵢ (eᵢ - Kᵢ) ≥ 0` is Lyapunov stable for forward
-- solutions with positive initial densities.
private theorem stable_coexistence {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂)
    (hh₂ : 0 ≤ h₂) {e : Fin 3 → ℝ} (he : ∀ i, 0 < e i)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0)
    (hΛ₁ : 0 ≤ 1 + γ₁ * h₁ * (e 0 - K₁)) (hΛ₂ : 0 ≤ 1 + γ₂ * h₂ * (e 1 - K₂)) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 3 → ℝ,
      IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x →
      x 0 ∈ {y : Fin 3 → ℝ | ∀ i, 0 < y i} → ‖x 0 - e‖ < δ → ∀ t, 0 ≤ t → ‖x t - e‖ < ε := by
  intro ε hε
  set Γ₁ := β₁ / (1 + γ₁ * h₁ * e 0) with hΓ₁def
  set Γ₂ := β₂ / (1 + γ₂ * h₂ * e 1) with hΓ₂def
  have hΓ₁ : 0 < Γ₁ := div_pos hβ₁ (one_add_pos hγ₁ hh₁ (he 0).le)
  have hΓ₂ : 0 < Γ₂ := div_pos hβ₂ (one_add_pos hγ₂ hh₂ (he 1).le)
  set ε' := min ε (min (min (e 0) (e 1)) (e 2)) / 2 with hε'def
  have hmin : 0 < min ε (min (min (e 0) (e 1)) (e 2)) :=
    lt_min hε (lt_min (lt_min (he 0) (he 1)) (he 2))
  have hε' : 0 < ε' := by positivity
  have hle : min ε (min (min (e 0) (e 1)) (e 2)) ≤ ε ∧
      min ε (min (min (e 0) (e 1)) (e 2)) ≤ e 0 ∧
      min ε (min (min (e 0) (e 1)) (e 2)) ≤ e 1 ∧
      min ε (min (min (e 0) (e 1)) (e 2)) ≤ e 2 :=
    ⟨min_le_left _ _, (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hε'ε : ε' < ε := by linarith [hle.1]
  have hε'₀ : ε' < e 0 := by linarith [hle.2.1]
  have hε'₁ : ε' < e 1 := by linarith [hle.2.2.1]
  have hε'₂ : ε' < e 2 := by linarith [hle.2.2.2]
  set m₀ := min (lyapunovIntegral id (e 0) (e 0 - ε')) (lyapunovIntegral id (e 0) (e 0 + ε'))
  set m₁ := min (lyapunovIntegral id (e 1) (e 1 - ε')) (lyapunovIntegral id (e 1) (e 1 + ε'))
  set m₂ := min (lyapunovIntegral id (e 2) (e 2 - ε')) (lyapunovIntegral id (e 2) (e 2 + ε'))
  have hm₀ : 0 < m₀ := lt_min
    (lyapunovIntegral_pos li_hc li_hp li_hm (he 0) (by linarith) (by linarith))
    (lyapunovIntegral_pos li_hc li_hp li_hm (he 0) (by linarith) (by linarith))
  have hm₁ : 0 < m₁ := lt_min
    (lyapunovIntegral_pos li_hc li_hp li_hm (he 1) (by linarith) (by linarith))
    (lyapunovIntegral_pos li_hc li_hp li_hm (he 1) (by linarith) (by linarith))
  have hm₂ : 0 < m₂ := lt_min
    (lyapunovIntegral_pos li_hc li_hp li_hm (he 2) (by linarith) (by linarith))
    (lyapunovIntegral_pos li_hc li_hp li_hm (he 2) (by linarith) (by linarith))
  set m := min (min (Γ₁ * m₀) (Γ₂ * m₁)) m₂ with hmdef
  have hm : 0 < m := lt_min (lt_min (mul_pos hΓ₁ hm₀) (mul_pos hΓ₂ hm₁)) hm₂
  -- a small value of `V` at a positive state forces closeness to `e`
  have hclose : ∀ y : Fin 3 → ℝ, (∀ i, 0 < y i) →
      lyapunovCoexistence β₁ β₂ γ₁ h₁ γ₂ h₂ e y < m → ‖y - e‖ < ε := by
    intro y hy hVy
    have t0 := mul_nonneg hΓ₁.le (li_nonneg (he 0) (hy 0))
    have t1 := mul_nonneg hΓ₂.le (li_nonneg (he 1) (hy 1))
    have t2 := li_nonneg (he 2) (hy 2)
    have hV : lyapunovCoexistence β₁ β₂ γ₁ h₁ γ₂ h₂ e y = Γ₁ * lyapunovIntegral id (e 0) (y 0) +
        Γ₂ * lyapunovIntegral id (e 1) (y 1) + lyapunovIntegral id (e 2) (y 2) := rfl
    have hm1 : m ≤ Γ₁ * m₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hm2 : m ≤ Γ₂ * m₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hm3 : m ≤ m₂ := min_le_right _ _
    have hl₀ : lyapunovIntegral id (e 0) (y 0) < m₀ :=
      lt_of_mul_lt_mul_left (by linarith) hΓ₁.le
    have hl₁ : lyapunovIntegral id (e 1) (y 1) < m₁ :=
      lt_of_mul_lt_mul_left (by linarith) hΓ₂.le
    have hl₂ : lyapunovIntegral id (e 2) (y 2) < m₂ := by linarith
    have hy0 : |y 0 - e 0| < ε' := abs_sub_lt_of_lyapunovIntegral_lt li_hc li_hp li_hm (he 0)
      hε' hε'₀ (hy 0) (hl₀.trans_le (min_le_left _ _)) (hl₀.trans_le (min_le_right _ _))
    have hy1 : |y 1 - e 1| < ε' := abs_sub_lt_of_lyapunovIntegral_lt li_hc li_hp li_hm (he 1)
      hε' hε'₁ (hy 1) (hl₁.trans_le (min_le_left _ _)) (hl₁.trans_le (min_le_right _ _))
    have hy2 : |y 2 - e 2| < ε' := abs_sub_lt_of_lyapunovIntegral_lt li_hc li_hp li_hm (he 2)
      hε' hε'₂ (hy 2) (hl₂.trans_le (min_le_left _ _)) (hl₂.trans_le (min_le_right _ _))
    rw [pi_norm_lt_iff hε]
    intro i
    fin_cases i
    · change ‖y 0 - e 0‖ < ε
      rw [Real.norm_eq_abs]
      linarith
    · change ‖y 1 - e 1‖ < ε
      rw [Real.norm_eq_abs]
      linarith
    · change ‖y 2 - e 2‖ < ε
      rw [Real.norm_eq_abs]
      linarith
  -- `V` is small near `e`
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.continuousAt_iff.1 (li_hasDerivAt (he 0) (he 0)).continuousAt
    (m / (3 * Γ₁)) (by positivity)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1 (li_hasDerivAt (he 1) (he 1)).continuousAt
    (m / (3 * Γ₂)) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.continuousAt_iff.1 (li_hasDerivAt (he 2) (he 2)).continuousAt
    (m / 3) (by positivity)
  refine ⟨min (min δ₀ δ₁) δ₂, by positivity, fun x hx hx0 hδ t ht => ?_⟩
  have hx0' : ∀ i, 0 < x 0 i := hx0
  have hc : ∀ i, |x 0 i - e i| < min (min δ₀ δ₁) δ₂ :=
    fun i => (norm_le_pi_norm (x 0 - e) i).trans_lt hδ
  have hv0 := hδ₀' (x := x 0 0) (by
    rw [Real.dist_eq]; exact (hc 0).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hv1 := hδ₁' (x := x 0 1) (by
    rw [Real.dist_eq]; exact (hc 1).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hv2 := hδ₂' (x := x 0 2) (by
    rw [Real.dist_eq]; exact (hc 2).trans_le (min_le_right _ _))
  rw [lyapunovIntegral_self, Real.dist_eq, sub_zero] at hv0 hv1 hv2
  have hVx0 : lyapunovCoexistence β₁ β₂ γ₁ h₁ γ₂ h₂ e (x 0) < m := by
    have e1 : Γ₁ * (m / (3 * Γ₁)) = m / 3 := by
      field_simp
    have e2 : Γ₂ * (m / (3 * Γ₂)) = m / 3 := by
      field_simp
    have i1 : Γ₁ * lyapunovIntegral id (e 0) (x 0 0) < m / 3 := by
      rw [← e1]
      exact mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt hv0) hΓ₁
    have i2 : Γ₂ * lyapunovIntegral id (e 1) (x 0 1) < m / 3 := by
      rw [← e2]
      exact mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt hv1) hΓ₂
    have i3 : lyapunovIntegral id (e 2) (x 0 2) < m / 3 := (le_abs_self _).trans_lt hv2
    simp only [lyapunovCoexistence]
    linarith
  have hanti := lyapunovCoexistence_antitoneOn hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ he hfe hΛ₁ hΛ₂
    hx hx0'
  exact hclose (x t) (forwardSolution_pos hγ₁ hh₁ hγ₂ hh₂ hx hx0' ht)
    ((hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht).trans_lt hVx0)

end Coexistence

/-- **Global stability of a coexistence equilibrium of the apparent-competition model.** Let
$K_1, K_2, \beta_1, \beta_2, \gamma_1, \gamma_2$ be positive, $h_1, h_2 \ge 0$ and $\theta$ real,
and let $f_i(s) = \gamma_i s / (1 + \gamma_i h_i s)$. Let $e = (u_*, v_*, w_*)$ be a state with
three positive coordinates at which the vector field of the apparent-competition model with
responses $f_1, f_2$ vanishes, and suppose $1 + \gamma_1 h_1 (u_* - K_1) \ge 0$ and
$1 + \gamma_2 h_2 (v_* - K_2) \ge 0$. Then $e$ is globally asymptotically stable relative to the
open positive orthant: it is Lyapunov stable for forward solutions with positive initial
densities, in the maximum norm, and every such solution tends to it.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Lemma 5.6, p. 24, and Lemma 5.3,
p. 23)][lou2025apparent]. Lemma 5.6 is the case $h_1, h_2 > 0$, where the two conditions read
$K_1 \le 1 / (\gamma_1 h_1) + u_*$ and $K_2 \le 1 / (\gamma_2 h_2) + v_*$, under the extra
assumption $0 < \theta < \beta_1 f_1(K_1) + \beta_2 f_2(K_2)$; Lemma 5.3 is the case
$h_1 = h_2 = 0$ at the state $P_*$. The case of one zero and one positive handling time is
derived here. -/
theorem hollingII_isGloballyAsymptoticallyStableOn_of_coexistence
    {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂) {e : Fin 3 → ℝ}
    (he : ∀ i, 0 < e i)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0)
    (hΛ₁ : 0 ≤ 1 + γ₁ * h₁ * (e 0 - K₁)) (hΛ₂ : 0 ≤ 1 + γ₂ * h₂ * (e 1 - K₂)) :
    IsGloballyAsymptoticallyStableOn K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)
      {x | ∀ i, 0 < x i} e :=
  ⟨stable_coexistence hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ he hfe hΛ₁ hΛ₂,
    fun _ hx h0 => tendsto_coexistence hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ he hfe hΛ₁ hΛ₂ hx h0⟩

/-- **Holling type II apparent competition: global stability of a coexistence equilibrium in
$\Lambda_*$.** Let $K_1, K_2, \beta_1, \beta_2, \gamma_1, h_1, \gamma_2, h_2$ be positive and
$\theta$ real, let $f_i(s) = \gamma_i s / (1 + \gamma_i h_i s)$ and
$\lambda_i = 1 / (\gamma_i h_i)$, and let $e = (u_*, v_*, w_*)$ be a state with three positive
coordinates at which the vector field of the apparent-competition model with responses
$f_1, f_2$ vanishes (a coexistence equilibrium). If $(K_1, K_2)$ lies in $\Lambda_*$, that is
$K_1 \le \lambda_1 + u_*$ and $K_2 \le \lambda_2 + v_*$, then $e$ is globally asymptotically
stable relative to the open positive orthant: it is Lyapunov stable for forward solutions with
positive initial densities, in the maximum norm, and every such solution tends to it.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Theorem 2.2 (iii), p. 6, proved as Lemma 5.6,
p. 24)][lou2025apparent], which assumes in addition $0 < \theta < L$ with
$L = \beta_1 f_1(K_1) + \beta_2 f_2(K_2)$. -/
theorem hollingII_isGloballyAsymptoticallyStableOn_coexistence
    {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂) {e : Fin 3 → ℝ}
    (he : ∀ i, 0 < e i)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0)
    (hΛ₁ : K₁ ≤ 1 / (γ₁ * h₁) + e 0) (hΛ₂ : K₂ ≤ 1 / (γ₂ * h₂) + e 1) :
    IsGloballyAsymptoticallyStableOn K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)
      {x | ∀ i, 0 < x i} e := by
  refine hollingII_isGloballyAsymptoticallyStableOn_of_coexistence hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁.le
    hγ₂ hh₂.le he hfe ?_ ?_
  · have hc := mul_pos hγ₁ hh₁
    have := mul_le_mul_of_nonneg_left hΛ₁ hc.le
    rw [mul_add, mul_one_div_cancel hc.ne'] at this
    nlinarith
  · have hc := mul_pos hγ₂ hh₂
    have := mul_le_mul_of_nonneg_left hΛ₂ hc.le
    rw [mul_add, mul_one_div_cancel hc.ne'] at this
    nlinarith

/-- **Holling type I apparent competition: global stability of coexistence.** Let
$K_1, K_2, \beta_1, \beta_2, \alpha_1, \alpha_2$ be positive, let $f_i(s) = \alpha_i s$,
$L_i = \beta_i \alpha_i K_i$, $L = L_1 + L_2$ and
$\theta_0 = \max\{(1 - \alpha_1 / \alpha_2) L_1, (1 - \alpha_2 / \alpha_1) L_2\}$, and suppose
$\theta_0 < \theta < L$. The coexistence state
$P_* = (K_1 ((\alpha_2 - \alpha_1) L_2 + \alpha_1 \theta), K_2 ((\alpha_1 - \alpha_2) L_1 +
\alpha_2 \theta), L - \theta) / (\alpha_1 L_1 + \alpha_2 L_2)$ is globally asymptotically stable
for the apparent-competition model with responses $f_1, f_2$, relative to the open positive
orthant: it is Lyapunov stable for forward solutions with positive initial densities, in the
maximum norm, and every such solution tends to it.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Theorem 2.1 (ii), p. 6, proved as Lemma 5.3,
p. 23)][lou2025apparent]. -/
theorem hollingI_isGloballyAsymptoticallyStableOn_coexistence {K₁ K₂ β₁ β₂ θ α₁ α₂ : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hθ₀ : hollingIThreshold K₁ K₂ β₁ β₂ α₁ α₂ < θ)
    (hθL : θ < β₁ * hollingI α₁ K₁ + β₂ * hollingI α₂ K₂) :
    IsGloballyAsymptoticallyStableOn K₁ K₂ β₁ β₂ θ (hollingI α₁) (hollingI α₂)
      {x | ∀ i, 0 < x i} (hollingICoexistence K₁ K₂ β₁ β₂ θ α₁ α₂) := by
  have hpos := (hollingICoexistence_pos_iff hK₁ hK₂ hβ₁ hβ₂ hα₁ hα₂).2 ⟨hθ₀, hθL⟩
  have hfe := field_hollingICoexistence K₁ K₂ β₁ β₂ θ α₁ α₂
  rw [hollingI_eq_hollingII_zero α₁, hollingI_eq_hollingII_zero α₂] at hfe ⊢
  exact hollingII_isGloballyAsymptoticallyStableOn_of_coexistence hK₁ hK₂ hβ₁ hβ₂ hα₁ le_rfl hα₂
    le_rfl hpos hfe (by simp) (by simp)

/-! ### Global stability of a semi-coexistence equilibrium -/

section SemiCoexistence

open MathlibExt.Analysis.ODE.BarrierDissipation MathlibExt.Analysis.ODE.LyapunovIntegral

-- The Lyapunov function `Γ₁ g(u*, u) + β₂ v + g(w*, w)` of a semi-coexistence equilibrium
-- `e = (u*, 0, w*)`, with `Γ₁ = β₁ / (1 + γ₁ h₁ u*)` (the source's Lemma 5.5).
private noncomputable def lyapunovSemiCoexistence (β₁ β₂ γ₁ h₁ : ℝ) (e y : Fin 3 → ℝ) : ℝ :=
  β₁ / (1 + γ₁ * h₁ * e 0) * lyapunovIntegral id (e 0) (y 0) + β₂ * y 1 +
    lyapunovIntegral id (e 2) (y 2)

-- The equilibrium relations of a semi-coexistence equilibrium `e = (u*, 0, w*)`.
private theorem semiCoexistence_relations {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hγ₁ : 0 < γ₁)
    (hh₁ : 0 ≤ h₁) {e : Fin 3 → ℝ} (he0 : 0 < e 0) (he1 : e 1 = 0) (he2 : 0 < e 2)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0) :
    e 2 * γ₁ = (1 - e 0 / K₁) * (1 + γ₁ * h₁ * e 0) ∧ β₁ * hollingII γ₁ h₁ (e 0) = θ := by
  have h0 := congrFun hfe 0
  have h2 := congrFun hfe 2
  rw [field_apply_zero, Pi.zero_apply] at h0
  rw [field_apply_two, Pi.zero_apply, he1] at h2
  have hf0 : hollingII γ₂ h₂ 0 = 0 := by simp [hollingII]
  rw [hf0, mul_zero, add_zero] at h2
  refine ⟨mul_gamma_eq_of_prey he0 (one_add_pos hγ₁ hh₁ he0.le) h0, ?_⟩
  have := (mul_eq_zero.1 h2).resolve_left he2.ne'
  linarith

-- Along a forward solution with positive densities, the orbital derivative of the Lyapunov
-- function of a semi-coexistence equilibrium.
private theorem exists_hasDerivAt_lyapunovSemiCoexistence {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ}
    (hK₁ : 0 < K₁) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂)
    {e : Fin 3 → ℝ} (he0 : 0 < e 0) (he1 : e 1 = 0) (he2 : 0 < e 2)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0) {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x)
    (h0 : ∀ i, 0 < x 0 i) {t : ℝ} (ht : 0 ≤ t) :
    ∃ V' : ℝ, HasDerivAt (fun s => lyapunovSemiCoexistence β₁ β₂ γ₁ h₁ e (x s)) V' t ∧
      V' = -(β₁ / (1 + γ₁ * h₁ * e 0) * (1 + γ₁ * h₁ * (e 0 + x t 0 - K₁)) *
          (x t 0 - e 0) ^ 2 / (K₁ * (1 + γ₁ * h₁ * x t 0))) +
        β₂ * x t 1 * (1 - x t 1 / K₂ - e 2 * (γ₂ / (1 + γ₂ * h₂ * x t 1))) := by
  have hpos := forwardSolution_pos hγ₁ hh₁ hγ₂ hh₂ hx h0 ht
  obtain ⟨heγ, hθe⟩ := semiCoexistence_relations hγ₁ hh₁ he0 he1 he2 hfe
  have d0 := (li_hasDerivAt he0 (hpos 0)).comp t (hasDerivAt_component hx ht 0)
  have d1 := hasDerivAt_component hx ht 1
  have d2 := (li_hasDerivAt he2 (hpos 2)).comp t (hasDerivAt_component hx ht 2)
  refine ⟨_, ((d0.const_mul (β₁ / (1 + γ₁ * h₁ * e 0))).add (d1.const_mul β₂)).add d2, ?_⟩
  rw [field_apply_zero, field_apply_one, field_apply_two]
  have p1 := prey_lyapunov_identity (β := β₁) (w := x t 2) hK₁.ne' hγ₁.ne' (hpos 0).ne'
    (one_add_pos hγ₁ hh₁ he0.le).ne' (one_add_pos hγ₁ hh₁ (hpos 0).le).ne' heγ
  have hv : β₂ * (x t 1 * (1 - x t 1 / K₂) - x t 2 * hollingII γ₂ h₂ (x t 1)) +
      (x t 2 - e 2) * (β₂ * hollingII γ₂ h₂ (x t 1)) =
      β₂ * x t 1 * (1 - x t 1 / K₂ - e 2 * (γ₂ / (1 + γ₂ * h₂ * x t 1))) := by
    rw [hollingII_eq_mul]
    ring
  have hw : (1 - e 2 / x t 2) * (x t 2 * (β₁ * hollingII γ₁ h₁ (x t 0) +
      β₂ * hollingII γ₂ h₂ (x t 1) - θ)) =
      (x t 2 - e 2) * (β₁ * (hollingII γ₁ h₁ (x t 0) - hollingII γ₁ h₁ (e 0))) +
        (x t 2 - e 2) * (β₂ * hollingII γ₂ h₂ (x t 1)) := by
    rw [← hθe]
    have := (hpos 2).ne'
    field_simp
    ring
  linear_combination p1 + hv + hw

-- The excluded prey's term of the orbital derivative is at most `-β₂ v² / K₂` while
-- `0 < v ≤ M` and `w* γ₂ ≥ 1 + γ₂ h₂ M`.
private theorem excluded_term_le {K₂ β₂ γ₂ h₂ c v M : ℝ} (hβ₂ : 0 < β₂) (hγ₂ : 0 < γ₂)
    (hh₂ : 0 ≤ h₂) (hv : 0 < v) (hvM : v ≤ M) (hc : 1 + γ₂ * h₂ * M ≤ c * γ₂) :
    β₂ * v * (1 - v / K₂ - c * (γ₂ / (1 + γ₂ * h₂ * v))) ≤ -(β₂ / K₂ * (v - 0) ^ 2) := by
  have hB := one_add_pos hγ₂ hh₂ hv.le
  have h1 : 1 ≤ c * (γ₂ / (1 + γ₂ * h₂ * v)) := by
    rw [mul_div_assoc', le_div_iff₀ hB, one_mul]
    have := mul_le_mul_of_nonneg_left hvM (mul_nonneg hγ₂.le hh₂)
    linarith
  have h2 : 0 < β₂ * v := mul_pos hβ₂ hv
  have e : β₂ / K₂ * (v - 0) ^ 2 = β₂ * v * (v / K₂) := by
    rw [sub_zero]
    ring
  rw [e]
  nlinarith

-- Every forward solution with positive initial densities whose excluded prey density stays at
-- most `M`, where `w* γ₂ ≥ 1 + γ₂ h₂ M`, tends to the semi-coexistence equilibrium `e`.
private theorem tendsto_semiCoexistence_of_le {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ M : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂)
    (hh₂ : 0 ≤ h₂) {e : Fin 3 → ℝ} (he0 : 0 < e 0) (he1 : e 1 = 0) (he2 : 0 < e 2)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0)
    (hΛ₁ : 0 ≤ 1 + γ₁ * h₁ * (e 0 - K₁)) (hM : 1 + γ₂ * h₂ * M ≤ e 2 * γ₂)
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x)
    (h0 : ∀ i, 0 < x 0 i) (hvM : ∀ t, 0 ≤ t → x t 1 ≤ M) : Tendsto x atTop (𝓝 e) := by
  set F := field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) with hF
  set V : ℝ → ℝ := fun s => lyapunovSemiCoexistence β₁ β₂ γ₁ h₁ e (x s) with hV
  have hpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i := fun t ht =>
    forwardSolution_pos hγ₁ hh₁ hγ₂ hh₂ hx h0 ht
  obtain ⟨heγ, -⟩ := semiCoexistence_relations hγ₁ hh₁ he0 he1 he2 hfe
  set Γ₁ := β₁ / (1 + γ₁ * h₁ * e 0) with hΓ₁def
  have hΓ₁ : 0 < Γ₁ := div_pos hβ₁ (one_add_pos hγ₁ hh₁ he0.le)
  choose V' hV' hV'eq using fun t (ht : 0 ≤ t) =>
    exists_hasDerivAt_lyapunovSemiCoexistence hK₁ hγ₁ hh₁ hγ₂ hh₂ he0 he1 he2 hfe hx h0 ht
  set W' : ℝ → ℝ := fun τ => if h : 0 ≤ τ then V' τ h else 0 with hW'
  have hVd : ∀ τ, 0 ≤ τ → HasDerivWithinAt V (W' τ) (Set.Ici 0) τ := fun τ hτ => by
    simpa [hW', hτ] using (hV' τ hτ).hasDerivWithinAt
  -- the orbital derivative, with the excluded prey's term bounded
  have hW'le₀ : ∀ τ, 0 ≤ τ → W' τ ≤ -(Γ₁ * (x τ 0 - e 0) ^ 2 *
      ((1 + γ₁ * h₁ * (e 0 + x τ 0 - K₁)) / (K₁ * (1 + γ₁ * h₁ * x τ 0)))) -
      β₂ / K₂ * (x τ 1 - 0) ^ 2 := fun τ hτ => by
    have heq : W' τ = V' τ hτ := by simp [hW', hτ]
    rw [heq, hV'eq τ hτ]
    have h1 := excluded_term_le (K₂ := K₂) hβ₂ hγ₂ hh₂ (hpos τ hτ 1) (hvM τ hτ) hM
    have e1 : β₁ / (1 + γ₁ * h₁ * e 0) * (1 + γ₁ * h₁ * (e 0 + x τ 0 - K₁)) *
        (x τ 0 - e 0) ^ 2 / (K₁ * (1 + γ₁ * h₁ * x τ 0)) = Γ₁ * (x τ 0 - e 0) ^ 2 *
          ((1 + γ₁ * h₁ * (e 0 + x τ 0 - K₁)) / (K₁ * (1 + γ₁ * h₁ * x τ 0))) := by ring
    rw [e1]
    linarith
  have hW'nonpos : ∀ τ, 0 ≤ τ → W' τ ≤ 0 := fun τ hτ => by
    have h1 := hW'le₀ τ hτ
    have r1 := coexistence_rate_nonneg hK₁ hγ₁ hh₁ (hpos τ hτ 0) hΛ₁
    have := mul_nonneg (mul_nonneg hΓ₁.le (sq_nonneg (x τ 0 - e 0))) r1
    have := mul_nonneg (div_pos hβ₂ hK₂).le (sq_nonneg (x τ 1 - 0))
    linarith
  have hanti := antitoneOn_of_deriv_nonpos_Ici hVd hW'nonpos
  have hterms : ∀ t, 0 ≤ t → 0 ≤ Γ₁ * lyapunovIntegral id (e 0) (x t 0) ∧
      0 ≤ β₂ * x t 1 ∧ 0 ≤ lyapunovIntegral id (e 2) (x t 2) ∧
      Γ₁ * lyapunovIntegral id (e 0) (x t 0) + β₂ * x t 1 +
        lyapunovIntegral id (e 2) (x t 2) ≤ V 0 := fun t ht =>
    ⟨mul_nonneg hΓ₁.le (li_nonneg he0 (hpos t ht 0)), mul_nonneg hβ₂.le (hpos t ht 1).le,
      li_nonneg he2 (hpos t ht 2), hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht⟩
  have hV0 : ∀ t, 0 ≤ t → 0 ≤ V t := fun t ht => by
    have h1 := mul_nonneg hΓ₁.le (li_nonneg he0 (hpos t ht 0))
    have h2 := mul_nonneg hβ₂.le (hpos t ht 1).le
    have h3 := li_nonneg he2 (hpos t ht 2)
    simp only [hV, lyapunovSemiCoexistence]
    linarith
  -- bounds
  have hub : ∀ t, 0 ≤ t → x t 0 ≤ max (x 0 0) K₁ :=
    prey_le_max (g := fun t => x t 2) (d := fun t => hollingII γ₁ h₁ (x t 0)) hK₁
      (fun t ht => hasDerivAt_component hx ht 0) rfl (fun t ht => hpos t ht 0)
      (fun t ht => mul_nonneg (hpos t ht 2).le (hollingII_nonneg hγ₁ hh₁ (hpos t ht 0).le))
  have hvb : ∀ t, 0 ≤ t → x t 1 ≤ max (x 0 1) K₂ :=
    prey_le_max (g := fun t => x t 2) (d := fun t => hollingII γ₂ h₂ (x t 1)) hK₂
      (fun t ht => hasDerivAt_component hx ht 1) rfl (fun t ht => hpos t ht 1)
      (fun t ht => mul_nonneg (hpos t ht 2).le (hollingII_nonneg hγ₂ hh₂ (hpos t ht 1).le))
  set B₁ := max (x 0 0) K₁
  set B₂ := max (x 0 1) K₂
  have hB₁ : 0 < B₁ := lt_max_of_lt_right hK₁
  have hB₂ : 0 < B₂ := lt_max_of_lt_right hK₂
  set W := 2 * (V 0 + e 2 * Real.log 2)
  have hwb : ∀ t, 0 ≤ t → x t 2 ≤ W := fun t ht => by
    obtain ⟨h1, h2, -, h4⟩ := hterms t ht
    have h5 := li_lower he2 (hpos t ht 2)
    linarith
  set umin := e 0 * Real.exp (-(V 0 / Γ₁ + e 0) / e 0)
  have humin : 0 < umin := mul_pos he0 (Real.exp_pos _)
  have hulb : ∀ t, 0 ≤ t → umin ≤ x t 0 := fun t ht => by
    refine le_of_li_le he0 (hpos t ht 0) ?_
    rw [le_div_iff₀ hΓ₁, mul_comm]
    obtain ⟨-, h2, h3, h4⟩ := hterms t ht
    linarith
  -- uniform dissipation rate for the first prey
  set κ₁ := (1 + γ₁ * h₁ * (e 0 - K₁) + γ₁ * h₁ * umin) / (K₁ * (1 + γ₁ * h₁ * B₁))
  have hκ₁ : 0 < κ₁ := by
    refine div_pos ?_ (mul_pos hK₁ (one_add_pos hγ₁ hh₁ hB₁.le))
    rcases hh₁.eq_or_lt with h | h
    · rw [← h]
      simp
    · have := mul_pos (mul_pos hγ₁ h) humin
      linarith
  have hrate₁ : ∀ τ, 0 ≤ τ → κ₁ ≤
      (1 + γ₁ * h₁ * (e 0 + x τ 0 - K₁)) / (K₁ * (1 + γ₁ * h₁ * x τ 0)) := fun τ hτ => by
    have hc := mul_nonneg hγ₁.le hh₁
    have hu := hpos τ hτ 0
    have hnum : 1 + γ₁ * h₁ * (e 0 - K₁) + γ₁ * h₁ * umin ≤
        1 + γ₁ * h₁ * (e 0 + x τ 0 - K₁) := by
      nlinarith [mul_le_mul_of_nonneg_left (hulb τ hτ) hc]
    have hnum0 : 0 ≤ 1 + γ₁ * h₁ * (e 0 - K₁) + γ₁ * h₁ * umin := by
      nlinarith [mul_nonneg hc humin.le]
    have hden : K₁ * (1 + γ₁ * h₁ * x τ 0) ≤ K₁ * (1 + γ₁ * h₁ * B₁) := by
      have := mul_le_mul_of_nonneg_left (hub τ hτ) hc
      exact mul_le_mul_of_nonneg_left (by linarith) hK₁.le
    exact div_le_div₀ (hnum0.trans hnum) hnum (mul_pos hK₁ (one_add_pos hγ₁ hh₁ hu.le)) hden
  -- derivative bounds
  have hM₁ : ∀ t, 0 ≤ t → |F (x t) 0| ≤ B₁ + B₁ ^ 2 / K₁ + W * (γ₁ * B₁) := fun t ht => by
    rw [hF, field_apply_zero]
    exact abs_prey_rate_le hK₁ hγ₁ hh₁ (hpos t ht 0) (hub t ht) (hpos t ht 2) (hwb t ht)
  have hM₂ : ∀ t, 0 ≤ t → |F (x t) 1| ≤ B₂ + B₂ ^ 2 / K₂ + W * (γ₂ * B₂) := fun t ht => by
    rw [hF, field_apply_one]
    exact abs_prey_rate_le hK₂ hγ₂ hh₂ (hpos t ht 1) (hvb t ht) (hpos t ht 2) (hwb t ht)
  have hM₃ : ∀ t, 0 ≤ t → |F (x t) 2| ≤ W * (β₁ * (γ₁ * B₁) + β₂ * (γ₂ * B₂) + |θ|) :=
    fun t ht => by
    rw [hF, field_apply_two]
    exact abs_predator_rate_le hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ (hpos t ht 0) (hub t ht) (hpos t ht 1)
      (hvb t ht) (hpos t ht 2) (hwb t ht)
  -- the prey densities converge
  have hlim₀ : Tendsto (fun t => x t 0) atTop (𝓝 (e 0)) :=
    tendsto_of_sq_dissipation (k := Γ₁ * κ₁) (mul_pos hΓ₁ hκ₁) hVd hV0 (fun τ hτ => by
      have h1 := hW'le₀ τ hτ
      have h2 := mul_le_mul_of_nonneg_left (hrate₁ τ hτ)
        (mul_nonneg hΓ₁.le (sq_nonneg (x τ 0 - e 0)))
      have h3 := mul_nonneg (div_pos hβ₂ hK₂).le (sq_nonneg (x τ 1 - 0))
      nlinarith) (fun τ hτ => hasDerivAt_component hx hτ 0) hM₁
  have hlim₁ : Tendsto (fun t => x t 1) atTop (𝓝 0) :=
    tendsto_of_sq_dissipation (k := β₂ / K₂) (div_pos hβ₂ hK₂) hVd hV0 (fun τ hτ => by
      have h1 := hW'le₀ τ hτ
      have r1 := coexistence_rate_nonneg hK₁ hγ₁ hh₁ (hpos τ hτ 0) hΛ₁
      have := mul_nonneg (mul_nonneg hΓ₁.le (sq_nonneg (x τ 0 - e 0))) r1
      linarith) (fun τ hτ => hasDerivAt_component hx hτ 1) hM₂
  -- Barbălat's lemma for the first prey, then the predator density converges
  have hlip := lipschitzOnWith_prey_rate (γ := γ₁) (h := h₁) (u := fun t => x t 0)
    (w := fun t => x t 2) hK₁ hγ₁ hh₁ (fun t ht => hasDerivAt_component hx ht 0)
    (fun t ht => hasDerivAt_component hx ht 2) hM₁ hM₃ (fun t ht => hpos t ht 0) hub
    (fun t ht => hpos t ht 2) hwb
  have hd₀ : Tendsto (fun t => x t 0 * (1 - x t 0 / K₁) - x t 2 * hollingII γ₁ h₁ (x t 0))
      atTop (𝓝 0) :=
    MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_lipschitzOnWith hlim₀
      (fun t ht => by simpa [hF, field_apply_zero] using hasDerivAt_component hx ht 0) hlip
  have hlim₂ : Tendsto (fun t => x t 2) atTop (𝓝 (e 2)) :=
    tendsto_predator_of_prey hγ₁ hh₁ he0 heγ (fun t ht => hpos t ht 0) hlim₀ hd₀
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · exact hlim₀
  · change Tendsto (fun t => x t 1) atTop (𝓝 (e 1))
    rw [he1]
    exact hlim₁
  · exact hlim₂

-- Along a forward solution with positive initial densities whose excluded prey density stays at
-- most `M`, where `w* γ₂ ≥ 1 + γ₂ h₂ M`, the Lyapunov function does not increase.
private theorem lyapunovSemiCoexistence_antitoneOn {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ M : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁)
    (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂) {e : Fin 3 → ℝ} (he0 : 0 < e 0) (he1 : e 1 = 0)
    (he2 : 0 < e 2) (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0)
    (hΛ₁ : 0 ≤ 1 + γ₁ * h₁ * (e 0 - K₁)) (hM : 1 + γ₂ * h₂ * M ≤ e 2 * γ₂)
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x)
    (h0 : ∀ i, 0 < x 0 i) (hvM : ∀ t, 0 ≤ t → x t 1 ≤ M) :
    AntitoneOn (fun s => lyapunovSemiCoexistence β₁ β₂ γ₁ h₁ e (x s)) (Set.Ici 0) := by
  choose V' hV' hV'eq using fun t (ht : 0 ≤ t) =>
    exists_hasDerivAt_lyapunovSemiCoexistence hK₁ hγ₁ hh₁ hγ₂ hh₂ he0 he1 he2 hfe hx h0 ht
  refine antitoneOn_of_deriv_nonpos_Ici (W' := fun τ => if h : 0 ≤ τ then V' τ h else 0)
    (fun τ hτ => by simpa [hτ] using (hV' τ hτ).hasDerivWithinAt) fun τ hτ => ?_
  simp only [hτ, dite_true]
  rw [hV'eq τ hτ]
  have hpos := forwardSolution_pos hγ₁ hh₁ hγ₂ hh₂ hx h0 hτ
  have h1 := excluded_term_le (K₂ := K₂) hβ₂ hγ₂ hh₂ (hpos 1) (hvM τ hτ) hM
  have r1 := coexistence_rate_nonneg hK₁ hγ₁ hh₁ (hpos 0) hΛ₁
  have g1 : 0 < β₁ / (1 + γ₁ * h₁ * e 0) := div_pos hβ₁ (one_add_pos hγ₁ hh₁ he0.le)
  have e1 : β₁ / (1 + γ₁ * h₁ * e 0) * (1 + γ₁ * h₁ * (e 0 + x τ 0 - K₁)) *
      (x τ 0 - e 0) ^ 2 / (K₁ * (1 + γ₁ * h₁ * x τ 0)) = β₁ / (1 + γ₁ * h₁ * e 0) *
        (x τ 0 - e 0) ^ 2 *
          ((1 + γ₁ * h₁ * (e 0 + x τ 0 - K₁)) / (K₁ * (1 + γ₁ * h₁ * x τ 0))) := by
    ring
  rw [e1]
  have := mul_nonneg (mul_nonneg g1.le (sq_nonneg (x τ 0 - e 0))) r1
  have := mul_nonneg (div_pos hβ₂ hK₂).le (sq_nonneg (x τ 1 - 0))
  linarith

-- A semi-coexistence equilibrium with `w* γ₂ ≥ 1 + γ₂ h₂ K₂` is Lyapunov stable for forward
-- solutions with positive initial densities.
private theorem stable_semiCoexistence {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂)
    (hh₂ : 0 ≤ h₂) {e : Fin 3 → ℝ} (he0 : 0 < e 0) (he1 : e 1 = 0) (he2 : 0 < e 2)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0)
    (hΛ₁ : 0 ≤ 1 + γ₁ * h₁ * (e 0 - K₁)) (hΛ₂ : 1 + γ₂ * h₂ * K₂ ≤ e 2 * γ₂) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 3 → ℝ,
      IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x →
      x 0 ∈ {y : Fin 3 → ℝ | ∀ i, 0 < y i} → ‖x 0 - e‖ < δ → ∀ t, 0 ≤ t → ‖x t - e‖ < ε := by
  intro ε hε
  set Γ₁ := β₁ / (1 + γ₁ * h₁ * e 0) with hΓ₁def
  have hΓ₁ : 0 < Γ₁ := div_pos hβ₁ (one_add_pos hγ₁ hh₁ he0.le)
  set ε' := min ε (min (e 0) (e 2)) / 2 with hε'def
  have hmin : 0 < min ε (min (e 0) (e 2)) := lt_min hε (lt_min he0 he2)
  have hε' : 0 < ε' := by positivity
  have hε'ε : ε' < ε := by linarith [min_le_left ε (min (e 0) (e 2))]
  have hε'₀ : ε' < e 0 := by
    linarith [(min_le_right ε (min (e 0) (e 2))).trans (min_le_left (e 0) (e 2))]
  have hε'₂ : ε' < e 2 := by
    linarith [(min_le_right ε (min (e 0) (e 2))).trans (min_le_right (e 0) (e 2))]
  set m₀ := min (lyapunovIntegral id (e 0) (e 0 - ε')) (lyapunovIntegral id (e 0) (e 0 + ε'))
  set m₂ := min (lyapunovIntegral id (e 2) (e 2 - ε')) (lyapunovIntegral id (e 2) (e 2 + ε'))
  have hm₀ : 0 < m₀ := lt_min
    (lyapunovIntegral_pos li_hc li_hp li_hm he0 (by linarith) (by linarith))
    (lyapunovIntegral_pos li_hc li_hp li_hm he0 (by linarith) (by linarith))
  have hm₂ : 0 < m₂ := lt_min
    (lyapunovIntegral_pos li_hc li_hp li_hm he2 (by linarith) (by linarith))
    (lyapunovIntegral_pos li_hc li_hp li_hm he2 (by linarith) (by linarith))
  set m := min (min (Γ₁ * m₀) (β₂ * ε')) m₂ with hmdef
  have hm : 0 < m := lt_min (lt_min (mul_pos hΓ₁ hm₀) (mul_pos hβ₂ hε')) hm₂
  have hclose : ∀ y : Fin 3 → ℝ, (∀ i, 0 < y i) →
      lyapunovSemiCoexistence β₁ β₂ γ₁ h₁ e y < m → ‖y - e‖ < ε := by
    intro y hy hVy
    have t0 := mul_nonneg hΓ₁.le (li_nonneg he0 (hy 0))
    have t1 := mul_pos hβ₂ (hy 1)
    have t2 := li_nonneg he2 (hy 2)
    have hV : lyapunovSemiCoexistence β₁ β₂ γ₁ h₁ e y = Γ₁ * lyapunovIntegral id (e 0) (y 0) +
        β₂ * y 1 + lyapunovIntegral id (e 2) (y 2) := rfl
    have hm1 : m ≤ Γ₁ * m₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hm2 : m ≤ β₂ * ε' := (min_le_left _ _).trans (min_le_right _ _)
    have hm3 : m ≤ m₂ := min_le_right _ _
    have hl₀ : lyapunovIntegral id (e 0) (y 0) < m₀ :=
      lt_of_mul_lt_mul_left (by linarith) hΓ₁.le
    have hl₁ : y 1 < ε' := lt_of_mul_lt_mul_left (by linarith) hβ₂.le
    have hl₂ : lyapunovIntegral id (e 2) (y 2) < m₂ := by linarith
    have hy0 : |y 0 - e 0| < ε' := abs_sub_lt_of_lyapunovIntegral_lt li_hc li_hp li_hm he0
      hε' hε'₀ (hy 0) (hl₀.trans_le (min_le_left _ _)) (hl₀.trans_le (min_le_right _ _))
    have hy2 : |y 2 - e 2| < ε' := abs_sub_lt_of_lyapunovIntegral_lt li_hc li_hp li_hm he2
      hε' hε'₂ (hy 2) (hl₂.trans_le (min_le_left _ _)) (hl₂.trans_le (min_le_right _ _))
    rw [pi_norm_lt_iff hε]
    intro i
    fin_cases i
    · change ‖y 0 - e 0‖ < ε
      rw [Real.norm_eq_abs]
      linarith
    · change ‖y 1 - e 1‖ < ε
      rw [he1, sub_zero, Real.norm_eq_abs, abs_of_pos (hy 1)]
      linarith
    · change ‖y 2 - e 2‖ < ε
      rw [Real.norm_eq_abs]
      linarith
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.continuousAt_iff.1 (li_hasDerivAt he0 he0).continuousAt
    (m / (3 * Γ₁)) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.continuousAt_iff.1 (li_hasDerivAt he2 he2).continuousAt
    (m / 3) (by positivity)
  refine ⟨min (min (min δ₀ δ₂) (m / (3 * β₂))) K₂, by positivity,
    fun x hx hx0 hδ t ht => ?_⟩
  have hx0' : ∀ i, 0 < x 0 i := hx0
  have hc : ∀ i, |x 0 i - e i| < min (min (min δ₀ δ₂) (m / (3 * β₂))) K₂ :=
    fun i => (norm_le_pi_norm (x 0 - e) i).trans_lt hδ
  have hv0 := hδ₀' (x := x 0 0) (by
    rw [Real.dist_eq]
    exact (hc 0).trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hv2 := hδ₂' (x := x 0 2) (by
    rw [Real.dist_eq]
    exact (hc 2).trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  rw [lyapunovIntegral_self, Real.dist_eq, sub_zero] at hv0 hv2
  have hc1 := hc 1
  rw [he1, sub_zero, abs_of_pos (hx0' 1)] at hc1
  have hv1 : x 0 1 < m / (3 * β₂) := hc1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hvK : x 0 1 ≤ K₂ := hc1.le.trans (min_le_right _ _)
  have hVx0 : lyapunovSemiCoexistence β₁ β₂ γ₁ h₁ e (x 0) < m := by
    have e1 : Γ₁ * (m / (3 * Γ₁)) = m / 3 := by
      field_simp
    have e2 : β₂ * (m / (3 * β₂)) = m / 3 := by
      field_simp
    have i1 : Γ₁ * lyapunovIntegral id (e 0) (x 0 0) < m / 3 := by
      rw [← e1]
      exact mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt hv0) hΓ₁
    have i2 : β₂ * x 0 1 < m / 3 := by
      rw [← e2]
      exact mul_lt_mul_of_pos_left hv1 hβ₂
    have i3 : lyapunovIntegral id (e 2) (x 0 2) < m / 3 := (le_abs_self _).trans_lt hv2
    simp only [lyapunovSemiCoexistence]
    linarith
  have hpos := fun t (ht : 0 ≤ t) => forwardSolution_pos hγ₁ hh₁ hγ₂ hh₂ hx hx0' ht
  have hvb : ∀ t, 0 ≤ t → x t 1 ≤ K₂ := fun t ht => by
    have := prey_le_max (g := fun t => x t 2) (d := fun t => hollingII γ₂ h₂ (x t 1)) hK₂
      (fun t ht => hasDerivAt_component hx ht 1) rfl (fun t ht => hpos t ht 1)
      (fun t ht => mul_nonneg (hpos t ht 2).le (hollingII_nonneg hγ₂ hh₂ (hpos t ht 1).le)) t ht
    rwa [max_eq_right hvK] at this
  have hanti := lyapunovSemiCoexistence_antitoneOn hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ he0 he1 he2
    hfe hΛ₁ hΛ₂ hx hx0' hvb
  exact hclose (x t) (hpos t ht)
    ((hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht).trans_lt hVx0)

-- Every forward solution starting in `D` tends to the semi-coexistence equilibrium.
private theorem tendsto_semiCoexistence {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁)
    (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂)
    (hh₂ : 0 ≤ h₂) {e : Fin 3 → ℝ} (he0 : 0 < e 0) (he1 : e 1 = 0) (he2 : 0 < e 2)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0)
    (hΛ₁ : 0 ≤ 1 + γ₁ * h₁ * (e 0 - K₁)) (hΛ₂ : 1 + γ₂ * h₂ * K₂ ≤ e 2 * γ₂)
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)) x)
    (h0 : ∀ i, 0 < x 0 i) (hD : x 0 1 ≤ K₂ ∨ 1 + γ₂ * h₂ * K₂ < e 2 * γ₂ ∨ h₂ = 0) :
    Tendsto x atTop (𝓝 e) := by
  have hpos := fun t (ht : 0 ≤ t) => forwardSolution_pos hγ₁ hh₁ hγ₂ hh₂ hx h0 ht
  have hvb : ∀ t, 0 ≤ t → x t 1 ≤ max (x 0 1) K₂ :=
    prey_le_max (g := fun t => x t 2) (d := fun t => hollingII γ₂ h₂ (x t 1)) hK₂
      (fun t ht => hasDerivAt_component hx ht 1) rfl (fun t ht => hpos t ht 1)
      (fun t ht => mul_nonneg (hpos t ht 2).le (hollingII_nonneg hγ₂ hh₂ (hpos t ht 1).le))
  have hzero : h₂ = 0 → Tendsto x atTop (𝓝 e) := fun hh0 =>
    tendsto_semiCoexistence_of_le (M := max (x 0 1) K₂) hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ he0 he1
      he2 hfe hΛ₁ (by rw [hh0] at hΛ₂ ⊢; simpa using hΛ₂) hx h0 hvb
  rcases hD with hv0 | hstrict | hh0
  · exact tendsto_semiCoexistence_of_le (M := K₂) hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ he0 he1 he2
      hfe hΛ₁ hΛ₂ hx h0 fun t ht => by
        have := hvb t ht
        rwa [max_eq_right hv0] at this
  · rcases hh₂.eq_or_lt with hh0 | hhpos
    · exact hzero hh0.symm
    -- the excluded prey density eventually stays below `K₂ + η`
    set η := (e 2 * γ₂ - 1 - γ₂ * h₂ * K₂) / (γ₂ * h₂) with hη
    have hc : 0 < γ₂ * h₂ := mul_pos hγ₂ hhpos
    have hηpos : 0 < η := div_pos (by linarith) hc
    have hηM : 1 + γ₂ * h₂ * (K₂ + η) = e 2 * γ₂ := by
      rw [hη]
      field_simp
      ring
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (eventually_le_of_deriv_le (t₀ := 0) (L := K₂ + η) (c := (K₂ + η) * η / K₂)
        (by positivity) (fun t ht => hasDerivAt_component hx ht.le 1) fun t ht hle => by
          rw [field_apply_one]
          have hv := hpos t ht.le 1
          have hf := mul_nonneg (hpos t ht.le 2).le (hollingII_nonneg hγ₂ hh₂ hv.le)
          have e1 : x t 1 * (1 - x t 1 / K₂) = -(x t 1 * (x t 1 - K₂) / K₂) := by
            field_simp
            ring
          have h1 : (K₂ + η) * η ≤ x t 1 * (x t 1 - K₂) := by
            have := mul_le_mul hle (by linarith : η ≤ x t 1 - K₂) hηpos.le hv.le
            linarith
          have h2 : (K₂ + η) * η / K₂ ≤ x t 1 * (x t 1 - K₂) / K₂ :=
            div_le_div_of_nonneg_right h1 hK₂.le
          linarith)
    set T₀ := max T 0
    have hT₀ : 0 ≤ T₀ := le_max_right _ _
    -- the solution from time `T₀` on
    have hy : IsForwardSolution (field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂))
        (fun s => x (T₀ + s)) := fun s hs =>
      HasDerivAt.comp_const_add T₀ s (hx (T₀ + s) (by linarith))
    have hlim := tendsto_semiCoexistence_of_le (M := K₂ + η) hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂
      he0 he1 he2 hfe hΛ₁ hηM.le hy (fun i => by simpa using hpos T₀ hT₀ i)
      (fun s hs => hT (T₀ + s) (by linarith [le_max_left T 0]))
    refine (hlim.comp (tendsto_atTop_add_const_right atTop (-T₀) tendsto_id)).congr fun t => ?_
    simp only [Function.comp, id]
    congr 1
    ring
  · exact hzero hh0

end SemiCoexistence

/-- **Global stability of a semi-coexistence equilibrium of the apparent-competition model.** Let
$K_1, K_2, \beta_1, \beta_2, \gamma_1, \gamma_2$ be positive, $h_1, h_2 \ge 0$ and $\theta$ real,
and let $f_i(s) = \gamma_i s / (1 + \gamma_i h_i s)$. Let $e = (u_*, 0, w_*)$ with $u_*, w_* > 0$
be a state at which the vector field of the apparent-competition model with responses $f_1, f_2$
vanishes, and suppose $1 + \gamma_1 h_1 (u_* - K_1) \ge 0$ and
$1 + \gamma_2 h_2 K_2 \le \gamma_2 w_*$. Let $D$ be the set of states with three positive
coordinates $(u, v, w)$ such that $v \le K_2$, or $1 + \gamma_2 h_2 K_2 < \gamma_2 w_*$, or
$h_2 = 0$. Then $e$ is globally asymptotically stable relative to $D$: it is Lyapunov stable for
forward solutions starting in $D$, in the maximum norm, and every such solution tends to it.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Lemma 5.5, p. 24, and Lemma 5.4,
p. 23)][lou2025apparent]. Lemma 5.5 is the case $h_1, h_2 > 0$ at the state $Q_1$, where the two
conditions read $K_1 \le 1 / (\gamma_1 h_1) + u_*$ and $K_2 / f_2(K_2) \le w_*$, with
$0 < \theta < \beta_1 f_1(K_1)$; Lemma 5.4 is the case $h_1 = h_2 = 0$ at the state $P_1$. The
case of one zero and one positive handling time is derived here. -/
theorem hollingII_isGloballyAsymptoticallyStableOn_of_semiCoexistence
    {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 ≤ h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 ≤ h₂) {e : Fin 3 → ℝ}
    (he0 : 0 < e 0) (he1 : e 1 = 0) (he2 : 0 < e 2)
    (hfe : field K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂) e = 0)
    (hΛ₁ : 0 ≤ 1 + γ₁ * h₁ * (e 0 - K₁)) (hΛ₂ : 1 + γ₂ * h₂ * K₂ ≤ e 2 * γ₂) :
    IsGloballyAsymptoticallyStableOn K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)
      {x | (∀ i, 0 < x i) ∧ (x 1 ≤ K₂ ∨ 1 + γ₂ * h₂ * K₂ < e 2 * γ₂ ∨ h₂ = 0)} e :=
  ⟨fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := stable_semiCoexistence hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ he0 he1 he2 hfe
      hΛ₁ hΛ₂ ε hε
    exact ⟨δ, hδ, fun x hx hx0 => h x hx hx0.1⟩,
    fun _ hx h0 => tendsto_semiCoexistence hK₁ hK₂ hβ₁ hβ₂ hγ₁ hh₁ hγ₂ hh₂ he0 he1 he2 hfe hΛ₁
      hΛ₂ hx h0.1 h0.2⟩

/-! ### Exchanging the two prey -/

section Swap

-- Exchanging the two prey densities.
private def swapPrey (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 1, x 0, x 2]

private theorem swapPrey_swapPrey (x : Fin 3 → ℝ) : swapPrey (swapPrey x) = x := by
  ext i
  fin_cases i <;> rfl

private theorem field_swapPrey (K₁ K₂ β₁ β₂ θ : ℝ) (f₁ f₂ : ℝ → ℝ) (x : Fin 3 → ℝ) :
    field K₂ K₁ β₂ β₁ θ f₂ f₁ (swapPrey x) = swapPrey (field K₁ K₂ β₁ β₂ θ f₁ f₂ x) := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · change x 2 * (β₂ * f₂ (x 1) + β₁ * f₁ (x 0) - θ) = x 2 * (β₁ * f₁ (x 0) + β₂ * f₂ (x 1) - θ)
    ring

private theorem norm_swapPrey_sub (x y : Fin 3 → ℝ) : ‖swapPrey x - swapPrey y‖ = ‖x - y‖ := by
  have key : ∀ a b : Fin 3 → ℝ, ‖swapPrey a - swapPrey b‖ ≤ ‖a - b‖ := fun a b => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    fin_cases i
    · exact norm_le_pi_norm (a - b) 1
    · exact norm_le_pi_norm (a - b) 0
    · exact norm_le_pi_norm (a - b) 2
  refine le_antisymm (key x y) ?_
  have := key (swapPrey x) (swapPrey y)
  rwa [swapPrey_swapPrey, swapPrey_swapPrey] at this

private theorem isForwardSolution_swapPrey {K₁ K₂ β₁ β₂ θ : ℝ} {f₁ f₂ : ℝ → ℝ}
    {x : ℝ → Fin 3 → ℝ} (hx : IsForwardSolution (field K₁ K₂ β₁ β₂ θ f₁ f₂) x) :
    IsForwardSolution (field K₂ K₁ β₂ β₁ θ f₂ f₁) (fun t => swapPrey (x t)) := by
  intro t ht
  rw [field_swapPrey, hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_pi.1 (hx t ht) 1
  · exact hasDerivAt_pi.1 (hx t ht) 0
  · exact hasDerivAt_pi.1 (hx t ht) 2

private theorem continuous_swapPrey : Continuous swapPrey := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 1
  · exact continuous_apply 0
  · exact continuous_apply 2

-- Global asymptotic stability is invariant under exchanging the two prey.
private theorem isGloballyAsymptoticallyStableOn_swapPrey {K₁ K₂ β₁ β₂ θ : ℝ} {f₁ f₂ : ℝ → ℝ}
    {D D' : Set (Fin 3 → ℝ)} {e : Fin 3 → ℝ}
    (h : IsGloballyAsymptoticallyStableOn K₂ K₁ β₂ β₁ θ f₂ f₁ D' e)
    (hD : ∀ x ∈ D, swapPrey x ∈ D') :
    IsGloballyAsymptoticallyStableOn K₁ K₂ β₁ β₂ θ f₁ f₂ D (swapPrey e) := by
  refine ⟨fun ε hε => ?_, fun x hx h0 => ?_⟩
  · obtain ⟨δ, hδ, hs⟩ := h.1 ε hε
    refine ⟨δ, hδ, fun x hx h0 hδx t ht => ?_⟩
    have h1 := norm_swapPrey_sub (x 0) (swapPrey e)
    rw [swapPrey_swapPrey] at h1
    have h2 := norm_swapPrey_sub (x t) (swapPrey e)
    rw [swapPrey_swapPrey] at h2
    have := hs (fun t => swapPrey (x t)) (isForwardSolution_swapPrey hx) (hD _ h0)
      (by rw [h1]; exact hδx) t ht
    rwa [h2] at this
  · have hlim := (continuous_swapPrey.tendsto e).comp
      (h.2 (fun t => swapPrey (x t)) (isForwardSolution_swapPrey hx) (hD _ h0))
    have e1 : (swapPrey ∘ fun t => swapPrey (x t)) = x := funext fun t => swapPrey_swapPrey (x t)
    rwa [e1] at hlim

end Swap

-- `Q₂` and `P₂` are `Q₁` and `P₁` with the two prey exchanged.
private theorem hollingIISemiCoexistence₂_eq (K₂ β₂ θ γ₂ h₂ : ℝ) :
    hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ =
      swapPrey (hollingIISemiCoexistence₁ K₂ β₂ θ γ₂ h₂) := by
  ext i
  fin_cases i <;> rfl

private theorem hollingISemiCoexistence₂_eq (K₂ β₂ θ α₂ : ℝ) :
    hollingISemiCoexistence₂ K₂ β₂ θ α₂ = swapPrey (hollingISemiCoexistence₁ K₂ β₂ θ α₂) := by
  ext i
  fin_cases i <;> rfl

/-- **Holling type II apparent competition: exclusion of the second prey.** Let
$K_1, K_2, \beta_1, \beta_2, \gamma_1, h_1, \gamma_2, h_2, \theta$ be positive, let
$f_i(s) = \gamma_i s / (1 + \gamma_i h_i s)$, $L_1 = \beta_1 f_1(K_1)$ and
$\lambda_1 = 1 / (\gamma_1 h_1)$, and suppose $\theta < L_1$. Let
$Q_1 = (u_{Q_1}, 0, w_{Q_1})$ with $u_{Q_1} = \theta / ((\beta_1 - h_1 \theta) \gamma_1)$ and
$w_{Q_1} = \beta_1 (L_1 - \theta) / (\gamma_1 f_1(K_1) (\beta_1 - h_1 \theta)^2)$. If
$(K_1, K_2)$ lies in $\Lambda_1$, that is $K_1 \le \lambda_1 + u_{Q_1}$ and
$K_2 / f_2(K_2) \le w_{Q_1}$, then $Q_1$ is globally asymptotically stable for the
apparent-competition model with responses $f_1, f_2$ relative to the set $D$ of initial states
with three positive coordinates and, in case $K_2 / f_2(K_2) = w_{Q_1}$, second coordinate at
most $K_2$: it is Lyapunov stable for forward solutions starting in $D$, in the maximum norm, and
every such solution tends to it.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Theorem 2.2 (i), p. 6, proved as Lemma
5.5, p. 24)][lou2025apparent]. -/
theorem hollingII_isGloballyAsymptoticallyStableOn_semiCoexistence₁
    {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂) (hθ : 0 < θ)
    (hθ₁ : θ < β₁ * hollingII γ₁ h₁ K₁)
    (hΛ : K₁ ≤ 1 / (γ₁ * h₁) + hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 0)
    (hΛ' : K₂ / hollingII γ₂ h₂ K₂ ≤ hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 2) :
    IsGloballyAsymptoticallyStableOn K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)
      {x | (∀ i, 0 < x i) ∧
        (K₂ / hollingII γ₂ h₂ K₂ = hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ 2 → x 1 ≤ K₂)}
      (hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁) := by
  obtain ⟨hu, hw⟩ := (hollingIISemiCoexistence₁_pos_iff hK₁ hβ₁ hγ₁ hh₁.le).2 ⟨hθ, hθ₁⟩
  have hfe := field_hollingIISemiCoexistence₁ (K₁ := K₁) (β₁ := β₁) K₂ β₂ θ γ₁ h₁ γ₂ h₂
    hK₁.ne' hβ₁.ne' (one_add_pos hγ₁ hh₁.le hK₁.le).ne'
  set Q := hollingIISemiCoexistence₁ K₁ β₁ θ γ₁ h₁ with hQ
  have hc := mul_pos hγ₁ hh₁
  have hΛ₁ : 0 ≤ 1 + γ₁ * h₁ * (Q 0 - K₁) := by
    have := mul_le_mul_of_nonneg_left hΛ hc.le
    rw [mul_add, mul_one_div_cancel hc.ne'] at this
    nlinarith
  rw [div_hollingII_self hγ₂ hh₂.le hK₂] at hΛ'
  have hΛ₂ : 1 + γ₂ * h₂ * K₂ ≤ Q 2 * γ₂ := by
    rwa [div_le_iff₀ hγ₂] at hΛ'
  have h := hollingII_isGloballyAsymptoticallyStableOn_of_semiCoexistence hK₁ hK₂ hβ₁ hβ₂ hγ₁
    hh₁.le hγ₂ hh₂.le hu rfl hw hfe hΛ₁ hΛ₂
  refine ⟨fun ε hε => ?_, fun x hx h0 => h.2 x hx ⟨h0.1, ?_⟩⟩
  · obtain ⟨δ, hδ, hs⟩ := h.1 ε hε
    refine ⟨δ, hδ, fun x hx h0 => hs x hx ⟨h0.1, ?_⟩⟩
    rw [div_hollingII_self hγ₂ hh₂.le hK₂] at h0
    rcases eq_or_lt_of_le hΛ₂ with heq | hlt
    · left
      refine h0.2 ?_
      rw [div_eq_iff hγ₂.ne']
      linarith
    · exact Or.inr (Or.inl hlt)
  · rw [div_hollingII_self hγ₂ hh₂.le hK₂] at h0
    rcases eq_or_lt_of_le hΛ₂ with heq | hlt
    · left
      refine h0.2 ?_
      rw [div_eq_iff hγ₂.ne']
      linarith
    · exact Or.inr (Or.inl hlt)

/-- **Holling type II apparent competition: exclusion of the first prey.** Let
$K_1, K_2, \beta_1, \beta_2, \gamma_1, h_1, \gamma_2, h_2, \theta$ be positive, let
$f_i(s) = \gamma_i s / (1 + \gamma_i h_i s)$, $L_2 = \beta_2 f_2(K_2)$ and
$\lambda_2 = 1 / (\gamma_2 h_2)$, and suppose $\theta < L_2$. Let
$Q_2 = (0, v_{Q_2}, w_{Q_2})$ with $v_{Q_2} = \theta / ((\beta_2 - h_2 \theta) \gamma_2)$ and
$w_{Q_2} = \beta_2 (L_2 - \theta) / (\gamma_2 f_2(K_2) (\beta_2 - h_2 \theta)^2)$. If
$(K_1, K_2)$ lies in $\Lambda_2$, that is $K_2 \le \lambda_2 + v_{Q_2}$ and
$K_1 / f_1(K_1) \le w_{Q_2}$, then $Q_2$ is globally asymptotically stable for the
apparent-competition model with responses $f_1, f_2$ relative to the set $D$ of initial states
with three positive coordinates and, in case $K_1 / f_1(K_1) = w_{Q_2}$, first coordinate at
most $K_1$: it is Lyapunov stable for forward solutions starting in $D$, in the maximum norm, and
every such solution tends to it.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Theorem 2.2 (ii), p. 6, proved as Lemma
5.5, p. 24)][lou2025apparent]. -/
theorem hollingII_isGloballyAsymptoticallyStableOn_semiCoexistence₂
    {K₁ K₂ β₁ β₂ θ γ₁ h₁ γ₂ h₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hγ₁ : 0 < γ₁) (hh₁ : 0 < h₁) (hγ₂ : 0 < γ₂) (hh₂ : 0 < h₂) (hθ : 0 < θ)
    (hθ₂ : θ < β₂ * hollingII γ₂ h₂ K₂)
    (hΛ : K₂ ≤ 1 / (γ₂ * h₂) + hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 1)
    (hΛ' : K₁ / hollingII γ₁ h₁ K₁ ≤ hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 2) :
    IsGloballyAsymptoticallyStableOn K₁ K₂ β₁ β₂ θ (hollingII γ₁ h₁) (hollingII γ₂ h₂)
      {x | (∀ i, 0 < x i) ∧
        (K₁ / hollingII γ₁ h₁ K₁ = hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂ 2 → x 0 ≤ K₁)}
      (hollingIISemiCoexistence₂ K₂ β₂ θ γ₂ h₂) := by
  rw [hollingIISemiCoexistence₂_eq] at hΛ hΛ' ⊢
  refine isGloballyAsymptoticallyStableOn_swapPrey
    (hollingII_isGloballyAsymptoticallyStableOn_semiCoexistence₁ hK₂ hK₁ hβ₂ hβ₁ hγ₂ hh₂ hγ₁ hh₁
      hθ hθ₂ hΛ hΛ') fun x hx => ⟨fun i => ?_, hx.2⟩
  fin_cases i
  · exact hx.1 1
  · exact hx.1 0
  · exact hx.1 2

/-- **Holling type I apparent competition: exclusion through the shared predator.** Let
$K_1, K_2, \beta_1, \beta_2, \alpha_1, \alpha_2, \theta$ be positive, let $f_i(s) = \alpha_i s$
and $L_i = \beta_i \alpha_i K_i$, and suppose
$\theta \le \theta_0 = \max\{(1 - \alpha_1 / \alpha_2) L_1, (1 - \alpha_2 / \alpha_1) L_2\}$.
If $\alpha_1 < \alpha_2$, the semi-coexistence state
$P_1 = (\theta / (\alpha_1 \beta_1), 0, (L_1 - \theta) / (\alpha_1 L_1))$ is globally
asymptotically stable for the apparent-competition model with responses $f_1, f_2$, relative to
the open positive orthant: it is Lyapunov stable for forward solutions with positive initial
densities, in the maximum norm, and every such solution tends to it. If $\alpha_2 < \alpha_1$,
the same holds for $P_2 = (0, \theta / (\alpha_2 \beta_2), (L_2 - \theta) / (\alpha_2 L_2))$.

Source: [Y. Lou, W. Tao and Z.-A. Wang, *Effects and biological consequences of the
predator-mediated apparent competition I: ODE models* (Theorem 2.1 (i), p. 6, proved as Lemma
5.4, p. 23)][lou2025apparent]. -/
theorem hollingI_isGloballyAsymptoticallyStableOn_semiCoexistence {K₁ K₂ β₁ β₂ θ α₁ α₂ : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hθ : 0 < θ) (hθ₀ : θ ≤ hollingIThreshold K₁ K₂ β₁ β₂ α₁ α₂) :
    (α₁ < α₂ → IsGloballyAsymptoticallyStableOn K₁ K₂ β₁ β₂ θ (hollingI α₁) (hollingI α₂)
        {x | ∀ i, 0 < x i} (hollingISemiCoexistence₁ K₁ β₁ θ α₁)) ∧
      (α₂ < α₁ → IsGloballyAsymptoticallyStableOn K₁ K₂ β₁ β₂ θ (hollingI α₁) (hollingI α₂)
        {x | ∀ i, 0 < x i} (hollingISemiCoexistence₂ K₂ β₂ θ α₂)) := by
  -- the exclusion of the second prey, for any parameters with `α₁ < α₂` and `θ ≤ θ₀`
  have key : ∀ {K₁ K₂ β₁ β₂ α₁ α₂ : ℝ}, 0 < K₁ → 0 < K₂ → 0 < β₁ → 0 < β₂ → 0 < α₁ →
      0 < α₂ → α₁ < α₂ → θ ≤ hollingIThreshold K₁ K₂ β₁ β₂ α₁ α₂ →
      IsGloballyAsymptoticallyStableOn K₁ K₂ β₁ β₂ θ (hollingI α₁) (hollingI α₂)
        {x | ∀ i, 0 < x i} (hollingISemiCoexistence₁ K₁ β₁ θ α₁) := by
    intro K₁ K₂ β₁ β₂ α₁ α₂ hK₁ hK₂ hβ₁ hβ₂ hα₁ hα₂ hlt hθ₀
    have hL₁ : 0 < β₁ * hollingI α₁ K₁ := by
      simp only [hollingI]
      positivity
    have hL₂ : 0 < β₂ * hollingI α₂ K₂ := by
      simp only [hollingI]
      positivity
    -- `θ ≤ (1 - α₁ / α₂) L₁`, since the other term of the maximum is negative
    have hneg : (1 - α₂ / α₁) * (β₂ * hollingI α₂ K₂) < 0 := by
      refine mul_neg_of_neg_of_pos ?_ hL₂
      rw [sub_neg, one_lt_div hα₁]
      exact hlt
    have hθ₁ : θ ≤ (1 - α₁ / α₂) * (β₁ * hollingI α₁ K₁) := by
      rcases le_total ((1 - α₁ / α₂) * (β₁ * hollingI α₁ K₁))
        ((1 - α₂ / α₁) * (β₂ * hollingI α₂ K₂)) with h | h
      · rw [hollingIThreshold, max_eq_right h] at hθ₀
        linarith
      · rwa [hollingIThreshold, max_eq_left h] at hθ₀
    have hθL : θ < β₁ * hollingI α₁ K₁ := by
      have : 0 < α₁ / α₂ * (β₁ * hollingI α₁ K₁) := by positivity
      nlinarith
    obtain ⟨hu, hw⟩ := (hollingISemiCoexistence₁_pos_iff hK₁ hβ₁ hα₁).2 ⟨hθ, hθL⟩
    have hfe := field_hollingISemiCoexistence₁ K₂ β₁ β₂ θ α₁ α₂ hK₁.ne'
    set P := hollingISemiCoexistence₁ K₁ β₁ θ α₁ with hP
    -- the condition `α₂ w_{P₁} ≥ 1`
    have hΛ₂ : 1 + α₂ * 0 * K₂ ≤ P 2 * α₂ := by
      have hP2 : P 2 = (β₁ * hollingI α₁ K₁ - θ) / (α₁ * (β₁ * hollingI α₁ K₁)) := rfl
      rw [hP2, mul_zero, zero_mul, add_zero, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
        one_mul]
      have e : (1 - α₁ / α₂) * (β₁ * hollingI α₁ K₁) * α₂ =
          α₂ * (β₁ * hollingI α₁ K₁) - α₁ * (β₁ * hollingI α₁ K₁) := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_right hθ₁ hα₂.le]
    rw [hollingI_eq_hollingII_zero α₁, hollingI_eq_hollingII_zero α₂] at hfe ⊢
    have h := hollingII_isGloballyAsymptoticallyStableOn_of_semiCoexistence hK₁ hK₂ hβ₁ hβ₂ hα₁
      le_rfl hα₂ le_rfl hu rfl hw hfe (by simp) hΛ₂
    refine ⟨fun ε hε => ?_, fun x hx h0 => h.2 x hx ⟨h0, Or.inr (Or.inr rfl)⟩⟩
    obtain ⟨δ, hδ, hs⟩ := h.1 ε hε
    exact ⟨δ, hδ, fun x hx h0 => hs x hx ⟨h0, Or.inr (Or.inr rfl)⟩⟩
  refine ⟨fun hlt => key hK₁ hK₂ hβ₁ hβ₂ hα₁ hα₂ hlt hθ₀, fun hlt => ?_⟩
  have hθ₀' : θ ≤ hollingIThreshold K₂ K₁ β₂ β₁ α₂ α₁ := by
    rw [hollingIThreshold, max_comm]
    exact hθ₀
  rw [hollingISemiCoexistence₂_eq]
  refine isGloballyAsymptoticallyStableOn_swapPrey
    (key hK₂ hK₁ hβ₂ hβ₁ hα₂ hα₁ hlt hθ₀') fun x hx i => ?_
  fin_cases i
  · exact hx 1
  · exact hx 0
  · exact hx 2

end Domains.Biology.Ecology.ApparentCompetition
