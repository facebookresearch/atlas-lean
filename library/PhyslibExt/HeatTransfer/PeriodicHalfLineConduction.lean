/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Periodic heat conduction on a half-line

## i. Overview

The ground below a flat surface is the half-line of depths $x \ge 0$, and its temperature
$u(x, t)$ obeys the heat equation $u_t = k\,u_{xx}$ with thermal diffusivity $k$, positive in the
physical setting. The surface temperature is $A_0 \cos(\omega t)$, of mean zero when
$\omega \ne 0$, with amplitude $A_0$ and angular frequency $\omega$. The definition needs no
sign conditions on $k$,
$\omega$ and $A_0$ and states none. The steady periodic response is the temperature field that
oscillates at the same frequency at every depth, stays bounded at depth and needs no initial
temperature. In complex notation it is the real part of $X(x)\,e^{i\omega t}$ for a complex depth
amplitude $X$ with $X(0) = A_0$.

Fields take the depth first and the time second, as `u x t`, and their partial derivatives are
the derivatives of the slices `fun s => u x s` and `fun y => u y t`.

## ii. Key results

- `IsBoundedSteadyPeriodicResponse`: the bounded steady periodic response of the half-line heat
  problem with a sinusoidal surface temperature.

## iii. Table of contents

- A. The half-line problem with a sinusoidal surface temperature

## iv. References

- [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§5.3.2)][lebl2026diffyqs]
-/

@[expose] public section

namespace PhyslibExt.HeatTransfer.PeriodicHalfLineConduction

/-! ## A. The half-line problem with a sinusoidal surface temperature -/

/-- **Half-line heat problem with sinusoidal surface temperature.** Let $k$, $\omega$ and $A_0$
be real numbers, and let $u$ assign a real temperature $u(x, t)$ to each depth $x$ below the
surface and each time $t$. Then $u$ is a bounded steady periodic response of the half-line heat
problem with thermal diffusivity $k$, angular frequency $\omega$ and surface amplitude $A_0$ when
all of the following hold.

* Jointly in $(x, t)$, $u$ is twice continuously differentiable on the half-plane $x > 0$ and
  continuous on the closed half-plane $x \ge 0$.
* $u$ solves the problem with surface temperature $A_0 \cos(\omega t)$, of mean zero when
  $\omega \ne 0$:
  $$u_t = k\,u_{xx} \quad (x > 0), \qquad u(0, t) = A_0 \cos(\omega t) \quad (t \in \mathbb{R}),$$
  with $u_t$ the derivative of $t \mapsto u(x, t)$ and $u_{xx}$ the second derivative of
  $x \mapsto u(x, t)$.
* There is a function $X : \mathbb{R} \to \mathbb{C}$ with $X(0) = A_0$, bounded as
  $x \to \infty$, such that for all $x \ge 0$ and all $t$
  $$u(x, t) = \operatorname{Re}\bigl(X(x)\,e^{i\omega t}\bigr)
    = V(x) \cos(\omega t) + W(x) \sin(\omega t),$$
  where $V(x) = \operatorname{Re} X(x)$ and $W(x) = -\operatorname{Im} X(x)$. In complex notation,
  $u = \operatorname{Re} h$ for $h(x, t) = X(x)\,e^{i\omega t}$.

No initial temperature is prescribed.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§5.3.2, Figure 5.5
and equation (5.11), p. 289; equation (5.12), p. 290; boundedness of the depth amplitude,
p. 291)][lebl2026diffyqs]. There the soil has a positive diffusivity $k$, the surface temperature
swings by an amplitude $A_0 > 0$ about its yearly mean, taken to be zero, and the angular frequency
$\omega > 0$ makes one cycle per year; the regularity of the solution is left implicit. -/
def IsBoundedSteadyPeriodicResponse (k ω A₀ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) {p : ℝ × ℝ | 0 < p.1} ∧
  ContinuousOn (Function.uncurry u) {p : ℝ × ℝ | 0 ≤ p.1} ∧
  (∀ x t : ℝ, 0 < x → deriv (fun s => u x s) t = k * iteratedDeriv 2 (fun y => u y t) x) ∧
  (∀ t : ℝ, u 0 t = A₀ * Real.cos (ω * t)) ∧
  ∃ X : ℝ → ℂ, X 0 = A₀ ∧ (∃ C : ℝ, ∀ᶠ x in Filter.atTop, ‖X x‖ ≤ C) ∧
    ∀ x t : ℝ, 0 ≤ x → u x t = (X x * Complex.exp (ω * t * Complex.I)).re

end PhyslibExt.HeatTransfer.PeriodicHalfLineConduction
