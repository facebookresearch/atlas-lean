/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A nonlinear Volterra equation with a time-dependent free term

For a real normed space `E`, a parameter type `Λ`, maps `k : ℝ → Λ → E` and
`K : ℝ → E → Λ → E`, a set `V ⊆ E` and a parameter `p : Λ`, this file defines

* `IsVolterraIntegralSolution k K V p J x`: the curve `x` solves the nonlinear Volterra equation
  `x(t) = k(t, p) + ∫₀ᵗ K(s, x(s), p) ds` on the interval `J`, which contains `0`, and is
  continuous there with values in `V`.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*][teschl2012ode]
-/

@[expose] public section

open Set MeasureTheory

namespace MathlibExt.Analysis.ODE

variable {E Λ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A nonlinear Volterra equation with a time-dependent free term.**
Let $E$ be a real normed space, let $\Lambda$ be a set of parameters, let
$k : \mathbb{R} \times \Lambda \to E$ and $K : \mathbb{R} \times E \times \Lambda \to E$ be maps,
let $V \subseteq E$ and fix $\lambda \in \Lambda$. A curve $x : \mathbb{R} \to E$ solves the
nonlinear Volterra equation

$$x(t) = k(t, \lambda) + \int_0^t K(s, x(s), \lambda)\, ds$$

on a set $J \subseteq \mathbb{R}$ when $J$ is an interval containing $0$, $x$ is continuous on $J$
with $x(t) \in V$ for every $t \in J$, and, for every $t \in J$, the map
$s \mapsto K(s, x(s), \lambda)$ is integrable between $0$ and $t$ and the equation holds at $t$.
The integral is oriented: for $t < 0$ it is $-\int_t^0 K(s, x(s), \lambda)\, ds$; when $E$ is not
complete, the integral is read as $0$. The free term $k$ varies with the time and the parameter,
and no derivative of it enters the equation.

Source: introduced here, for any real normed space $E$, any set $\Lambda$, any maps $k$ and $K$,
any set $V$ and any interval $J$ containing $0$, as the nonlinear Volterra integral equation of
[G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§9.4, (9.49)–(9.50),
p. 271)][teschl2012ode], which is posed there for $V$ closed in $\mathbb{R}^n$, $\Lambda$ a
compact subset of $\mathbb{R}^n$ and $I = [-T, T]$ with $T > 0$, with $k$ continuous from
$I \times \Lambda$ to $V$ and $K$ continuous from $I \times V \times \Lambda$ to $\mathbb{R}^n$. -/
def IsVolterraIntegralSolution (k : ℝ → Λ → E) (K : ℝ → E → Λ → E) (V : Set E) (p : Λ)
    (J : Set ℝ) (x : ℝ → E) : Prop :=
  0 ∈ J ∧ J.OrdConnected ∧ ContinuousOn x J ∧ MapsTo x J V ∧
    ∀ t ∈ J, IntervalIntegrable (fun s ↦ K s (x s) p) volume 0 t ∧
      x t = k t p + ∫ s in (0 : ℝ)..t, K s (x s) p

end MathlibExt.Analysis.ODE
