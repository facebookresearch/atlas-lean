/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.NhdsSet
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Stability of a set and the first variational equation

For an autonomous differential equation `x' = f(x)` on a real normed space `E`, this file defines

* `IsLyapunovStableSet f Γ`: the set `Γ` is stable, in that every neighborhood of `Γ` contains a
  neighborhood of `Γ` from which every solution stays in the first one while it is defined and
  can be continued to all times `t ≥ 0`;
* `IsVariationalSolution f γ v`: the curve `v` solves the first variational equation
  `v' = Df(γ(t)) v` of `f` along the curve `γ`, with `Df(γ(t))` read as `0` where `f` is not
  differentiable.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*][teschl2012ode]
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Stability of a set.**
Let $E$ be a real normed space, let $f : E \to E$ and let $\Gamma \subseteq E$. For $T > 0$, a
solution of $x' = f(x)$ on $[0, T)$ is a map $x : \mathbb{R} \to E$ with a two-sided derivative
$x'(t) = f(x(t))$ at every $t \in [0, T)$; a forward solution is a map with this derivative at
every $t \ge 0$ (`IsForwardSolution`). The set $\Gamma$ is stable when each neighborhood $U$ of
$\Gamma$ contains a neighborhood $V$ of $\Gamma$ such that, for every $T > 0$, every solution $x$ of
$x' = f(x)$ on $[0, T)$ with $x(0) \in V$ satisfies $x(t) \in U$ for every $t \in [0, T)$ and
agrees on $[0, T)$ with a forward solution. So every solution that starts in $V$ stays in $U$
while it is defined, and can be continued to all times $t \ge 0$. A neighborhood of $\Gamma$ is a
set that contains an open set containing $\Gamma$; the neighborhoods are of $\Gamma$ as a whole,
and no point of $\Gamma$ is compared with a moving point on it.

Source: introduced here, for any set $\Gamma$ and any map $f$ on a real normed space, as the
stability of an orbit of [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§12.1, p. 315; §6.2, p. 188)][teschl2012ode], which is defined there for an orbit of
$x' = f(x)$, in a section on periodic solutions, with $f$ of class $C^1$ on an open subset of
$\mathbb{R}^n$, by asking that every solution starting in $V$ remain in $U$ at every time
$t \ge 0$; here a solution is counted on every interval $[0, T)$ on which it is defined, and it
must also be continued to a forward solution. -/
def IsLyapunovStableSet (f : E → E) (Γ : Set E) : Prop :=
  ∀ U ∈ 𝓝ˢ Γ, ∃ V ∈ 𝓝ˢ Γ, V ⊆ U ∧ ∀ T, 0 < T → ∀ x : ℝ → E,
    (∀ t ∈ Ico 0 T, HasDerivAt x (f (x t)) t) → x 0 ∈ V →
      (∀ t ∈ Ico 0 T, x t ∈ U) ∧ ∃ y, IsForwardSolution f y ∧ ∀ t ∈ Ico 0 T, y t = x t

/-- **First variational equation along a curve.**
Let $E$ be a real normed space, let $f : E \to E$ and let $\gamma : \mathbb{R} \to E$ be a curve.
Write $A(t) = Df(\gamma(t))$ for the Fréchet derivative of $f$ at $\gamma(t)$, a continuous linear
map of $E$, taken to be $0$ where $f$ is not differentiable (`fderiv`). A curve
$v : \mathbb{R} \to E$ solves the first variational equation of $x' = f(x)$ along $\gamma$ when

$$v'(t) = A(t)\,v(t) \quad \text{for every } t \in \mathbb{R}.$$

Where $f$ is differentiable at $\gamma(t)$, $A(t)$ is its derivative there; so when $\gamma$ is a
periodic solution of $x' = f(x)$ and $f$ is differentiable at every point $\gamma(t)$, the
equation is the first variational equation along that periodic solution.

Source: introduced here, for any map $f$ on a real normed space and any curve $\gamma$, as the
first variational equation of [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§12.1, pp. 315–316, (12.2)–(12.4); §2.4, p. 46, (2.49); §6.2, p. 188)][teschl2012ode], which is
defined there along a periodic solution $\gamma$ of $x' = f(x)$, with $f$ of class $C^1$ on an
open subset of $\mathbb{R}^n$, and in §2.4 along a solution of a nonautonomous equation. -/
def IsVariationalSolution (f : E → E) (γ v : ℝ → E) : Prop :=
  ∀ t, HasDerivAt v (fderiv ℝ f (γ t) (v t)) t

end MathlibExt.Analysis.ODE
