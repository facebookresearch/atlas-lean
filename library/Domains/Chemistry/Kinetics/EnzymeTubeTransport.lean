/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import MathlibExt.Analysis.Calculus.HigherPartials

/-!
# Enzyme transport in a tube without diffusion

Substrate and enzyme enter a semi-infinite tube and are carried along it by Poiseuille flow, while
the reaction $S + E \rightleftharpoons C \to E + P$ takes place. Without diffusion, the fluid at one
distance from the axis does not mix with the rest. The concentrations there are functions of the
travel time $y$ from the inlet and of the time $t$. `IsSolution` states the equations, the initial
data and the inlet data for them, in dimensionless variables.

## Conventions

* A point `q : Fin 2 → ℝ` stands for $(y, t)$, with $y$ = `q 0` and $t$ = `q 1`.
* The derivatives $\partial_y$ and $\partial_t$ are `MetaMathlibExt.partialDeriv`, which is $0$
  where the partial derivative does not exist. Therefore `IsSolution` also asks that they exist.
* The equations hold where $y, t > 0$ and $y \ne t$. The front $y = t$ is the path of the fluid that
  is at the inlet at time $0$. The concentrations may jump there.
* The initial data and the inlet data are values on the two axes. `IsSolution` does not ask that the
  concentrations inside the tube tend to them. A result that needs this has to assume it.

## References

* [A. C. Fowler, *Convective Diffusion of an Enzyme Reaction*
  (§1, (1); §2, (6a), (8), (10), (14) and (16); §3, (17)–(22))][fowler1977convective]
-/

@[expose] public section

open MathlibExt.Biology.Dynamics.MichaelisMenten (complexRate substrateRate)
open MetaMathlibExt (partialDeriv)

namespace Domains.Chemistry.Kinetics.EnzymeTubeTransport

/-- **Enzyme transport in a tube without diffusion.** Let $k_1, k_{-1}, k_2 > 0$ (`k₁`, `kb`, `k₂`)
be the rates of binding, dissociation and product formation in the reaction
$S + E \rightleftharpoons C \to E + P$. Let $S_0, E_0 > 0$ be the inlet scales for the substrate and
for the total enzyme, and put

$$
\varepsilon = \frac{E_0}{S_0}, \qquad K_s = \frac{k_{-1} + k_2}{k_1 S_0}, \qquad
L_s = \frac{k_{-1}}{k_1 S_0}, \qquad \mu = K_s - L_s = \frac{k_2}{k_1 S_0}.
$$

Let $f$ be a real function with $f(t) \ge 0$ for $t > 0$, the scaled substrate feed. Real functions
$s$, $c$ and $p$ of $(y, t)$ solve the transport problem if they satisfy the following conditions.
At each point of the open regions $0 < y < t$ and $0 < t < y$, the partial derivatives of $s$, $c$
and $p$ in $y$ and in $t$ exist and, with $D = \partial_t + \partial_y$,

$$
\varepsilon Dc = s(1 - c) - K_s c, \qquad Ds = L_s c - s(1 - c), \qquad Dp = \mu c.
$$

Initially, $s = c = p = 0$ at $(y, 0)$ for $y > 0$. At the inlet, $s = f(t)$ and $c = p = 0$ at
$(0, t)$ for $t > 0$.

`IsSolution` includes the conditions on the constants and on $f$. It asks nothing on the front
$y = t$, and it does not ask that $s$, $c$ and $p$ tend to the data from inside the tube. In Lean,
the right-hand sides of the first two equations are the mass-action rates `complexRate` and
`substrateRate` with the rate constants $1$, $L_s$ and $\mu$ and the free enzyme $1 - c$.

The problem is that of a semi-infinite tube with Poiseuille flow, in scaled variables: $s$ and $p$
are the concentrations of substrate and product divided by $S_0$, and $c$ is the concentration of
the complex divided by $E_0$. The time $t$ is in units of $1/(k_1 E_0)$, the axial distance $x$ in
units of the centerline speed times this unit of time, and the radius $r$ in units of the tube
radius. At a fixed $0 \le r < 1$, $y = x/(1 - r^2)$.

Source: [A. C. Fowler, *Convective Diffusion of an Enzyme Reaction*
(§1, (1); §2, (6a), (8), (10), (14) and (16); §3, (17)–(22))][fowler1977convective]. -/
structure IsSolution (k₁ kb k₂ S₀ E₀ : ℝ) (f : ℝ → ℝ) (s c p : (Fin 2 → ℝ) → ℝ) : Prop where
  /-- The rate constants are positive. -/
  rates_pos : 0 < k₁ ∧ 0 < kb ∧ 0 < k₂
  /-- The inlet scales are positive. -/
  scales_pos : 0 < S₀ ∧ 0 < E₀
  /-- The feed is nonnegative. -/
  feed_nonneg : ∀ t, 0 < t → 0 ≤ f t
  /-- The partial derivatives exist off the front. -/
  lineDifferentiableAt : ∀ q : Fin 2 → ℝ, 0 < q 0 → 0 < q 1 → q 0 ≠ q 1 → ∀ i,
    LineDifferentiableAt ℝ s q (Pi.single i 1) ∧ LineDifferentiableAt ℝ c q (Pi.single i 1) ∧
      LineDifferentiableAt ℝ p q (Pi.single i 1)
  /-- The equation $\varepsilon Dc = s(1 - c) - K_s c$ for the complex. -/
  complex : ∀ q : Fin 2 → ℝ, 0 < q 0 → 0 < q 1 → q 0 ≠ q 1 →
    E₀ / S₀ * (partialDeriv c 1 q + partialDeriv c 0 q) =
      complexRate 1 (kb / (k₁ * S₀)) (k₂ / (k₁ * S₀)) (s q) (c q) (1 - c q)
  /-- The equation $Ds = L_s c - s(1 - c)$ for the substrate. -/
  substrate : ∀ q : Fin 2 → ℝ, 0 < q 0 → 0 < q 1 → q 0 ≠ q 1 →
    partialDeriv s 1 q + partialDeriv s 0 q =
      substrateRate 1 (kb / (k₁ * S₀)) (s q) (c q) (1 - c q)
  /-- The equation $Dp = \mu c$ for the product. -/
  product : ∀ q : Fin 2 → ℝ, 0 < q 0 → 0 < q 1 → q 0 ≠ q 1 →
    partialDeriv p 1 q + partialDeriv p 0 q = k₂ / (k₁ * S₀) * c q
  /-- The initial data $s = c = p = 0$ for $y > 0$. -/
  initial : ∀ y, 0 < y → s ![y, 0] = 0 ∧ c ![y, 0] = 0 ∧ p ![y, 0] = 0
  /-- The inlet data $s = f(t)$ and $c = p = 0$ for $t > 0$. -/
  inlet : ∀ t, 0 < t → s ![0, t] = f t ∧ c ![0, t] = 0 ∧ p ![0, t] = 0

end Domains.Chemistry.Kinetics.EnzymeTubeTransport
