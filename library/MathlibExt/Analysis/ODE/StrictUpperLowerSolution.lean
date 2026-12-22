/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Strict upper and lower solutions of a scalar differential equation

For a scalar field `f : ℝ → ℝ → ℝ` with domain `U ⊆ ℝ × ℝ` and reals `t₀` and `T`, this file
defines

* `IsStrictUpperSolution f U t₀ T b`: the real curve `b` stays in `U` and satisfies
  `b'(t) > f(t, b(t))` at every `t ∈ [t₀, T)`;
* `IsStrictLowerSolution f U t₀ T a`: the same with `a'(t) < f(t, a(t))`.

## Implementation notes

The curve is differentiable on `[t₀, T)`, with its derivative at the initial time read from the
right: the derivative is taken within `[t₀, T)` (`HasDerivWithinAt`). At a time `t` with
`t₀ < t < T` the interval is a neighbourhood of `t`, so this is the two-sided derivative, and at
`t₀` it is the derivative from the right; a curve differentiable on all of `ℝ` with the
inequality qualifies.
The derivative is asked to exist as a value `d` rather than read from `deriv`, which is `0` where
no derivative exists. The field is a function on all of `ℝ × ℝ`: only its values on `U` matter,
and `U = Set.univ` is the case of a field defined everywhere.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*][teschl2012ode]
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.ODE

/-- **Strict upper solution of a scalar ODE.** For a real scalar field $f(t, x)$ with domain
$U \subseteq \mathbb{R}^2$, whose values outside $U$ play no role, and reals $t_0$ and $T$, a real
curve $b$ is a strict upper solution of $u'(t) = f(t, u(t))$ on $[t_0, T)$ when, for every
$t \in [t_0, T)$, the point $(t, b(t))$ lies in $U$ and $b$ has a derivative $b'(t)$ at $t$ within
$[t_0, T)$, two-sided when $t > t_0$ and from the right at $t = t_0$, with

$$b'(t) > f(t, b(t)).$$

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§1.5, (1.64)–(1.65),
pp. 21–24)][teschl2012ode], where a differentiable curve satisfying this strict inequality for
$t \in [t_0, T)$ is a super or upper solution of $\dot x = f(t, x)$, an equation posed there for
$f$ on all of $\mathbb{R}^2$ (the case $U = \mathbb{R}^2$); the derivative at $t_0$ is read here
from the right. -/
def IsStrictUpperSolution (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) (t₀ T : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico t₀ T, (t, b t) ∈ U ∧ ∃ d, HasDerivWithinAt b d (Ico t₀ T) t ∧ f t (b t) < d

/-- **Strict lower solution of a scalar ODE.** For a real scalar field $f(t, x)$ with domain
$U \subseteq \mathbb{R}^2$, whose values outside $U$ play no role, and reals $t_0$ and $T$, a real
curve $a$ is a strict lower solution of $u'(t) = f(t, u(t))$ on $[t_0, T)$ when, for every
$t \in [t_0, T)$, the point $(t, a(t))$ lies in $U$ and $a$ has a derivative $a'(t)$ at $t$ within
$[t_0, T)$, two-sided when $t > t_0$ and from the right at $t = t_0$, with

$$a'(t) < f(t, a(t)).$$

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§1.5, (1.64) and
(1.66), pp. 21–24)][teschl2012ode], where a differentiable curve satisfying this strict inequality
for $t \in [t_0, T)$ is a sub or lower solution of $\dot x = f(t, x)$, an equation posed there
for $f$ on all of $\mathbb{R}^2$ (the case $U = \mathbb{R}^2$); the derivative at $t_0$ is read
here from the right. -/
def IsStrictLowerSolution (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) (t₀ T : ℝ) (a : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico t₀ T, (t, a t) ∈ U ∧ ∃ d, HasDerivWithinAt a d (Ico t₀ T) t ∧ d < f t (a t)

end MathlibExt.Analysis.ODE
