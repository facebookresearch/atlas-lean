/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.PDE.HeatStationaryProfile

/-!
# Stationary profile for heat flow with a fixed source

The heat flow $u_t = k u_{xx} + f(x)$ on $[0, L]$ with fixed endpoint temperatures has an explicit
stationary profile $v$, given by the Green kernel of the Dirichlet problem for $-k v'' = f$, and
every classical solution approaches $v$ at the rate $e^{-k(\pi/L)^2 t}$ of the first Dirichlet
mode. The profile part is proved in `MathlibExt.Analysis.PDE.HeatStationaryProfile`
(`stationaryProfile_spec`); the approach to the profile is stated here.
-/

namespace WantedExt.Analysis.HeatStationaryProfileWanted

open Set Filter

/-- **Stationary profile for heat flow with a fixed source.** Let $L > 0$ and $k > 0$, let $a, b$
be real, and let $f$ be a real function that is continuous on $[0, L]$. Let $u(x, t)$ be a
classical solution of $u_t = k u_{xx} + f(x)$ on $[0, L]$ for positive time, with fixed
temperatures $u(0, t) = a$ and $u(L, t) = b$: the function $u$ is continuous on
$[0, L] \times [0, \infty)$; for every $t > 0$ the function $x \mapsto u(x, t)$ is twice
continuously differentiable on $(0, L)$; for every $x \in (0, L)$ the function $t \mapsto u(x, t)$
is differentiable at every $t > 0$; and the equation holds at every point of
$(0, L) \times (0, \infty)$. Its initial temperature $g = u(\cdot, 0)$ is then continuous on
$[0, L]$ and compatible with the endpoint temperatures, $g(0) = a$ and $g(L) = b$. Put

$$v(x) = a\left(1 - \frac{x}{L}\right) + \frac{b x}{L} +
  \frac1k \int_0^L \min(x, y)\left(1 - \frac{\max(x, y)}{L}\right) f(y)\,dy.$$

Then $v(0) = a$ and $v(L) = b$, the function $v$ is twice differentiable on $(0, L)$ with
$-k v'' = f$ there, and

$$\sup_{0 \le x \le L} |u(x, t) - v(x)| = O\left(e^{-k(\pi/L)^2 t}\right)
  \quad (t \to \infty):$$

there is a constant $C$ with $|u(x, t) - v(x)| \le C e^{-k(\pi/L)^2 t}$ for every $x \in [0, L]$
and every sufficiently large $t$.

Source: [V. Ivrii, *Partial Differential Equations* (§6.1.1–§6.1.2, pp. 209–211 (not read;
unverified); Appendix 6.A, (6.A.14)–(6.A.17), p. 241 (not read; unverified))][ivrii2026pde]. -/
public theorem_wanted heatFlow_tendsto_stationaryProfile (L k a b : ℝ) (hL : 0 < L) (hk : 0 < k)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 L)) (u : ℝ → ℝ → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0))
    (hu0 : ∀ t, 0 < t → u 0 t = a) (huL : ∀ t, 0 < t → u L t = b)
    (hux : ∀ t, 0 < t → ContDiffOn ℝ 2 (fun x => u x t) (Ioo 0 L))
    (hut : ∀ x ∈ Ioo 0 L, ∀ t, 0 < t → DifferentiableAt ℝ (fun s => u x s) t)
    (heq : ∀ x ∈ Ioo 0 L, ∀ t, 0 < t →
      deriv (fun s => u x s) t = k * deriv (deriv fun y => u y t) x + f x) :
    let v : ℝ → ℝ := fun x => a * (1 - x / L) + b * x / L +
      1 / k * ∫ y in (0 : ℝ)..L, min x y * (1 - max x y / L) * f y
    v 0 = a ∧ v L = b ∧
      (∀ x ∈ Ioo 0 L, DifferentiableAt ℝ v x ∧ DifferentiableAt ℝ (deriv v) x ∧
        -k * deriv (deriv v) x = f x) ∧
      ∃ C : ℝ, ∀ᶠ t in atTop, ∀ x ∈ Icc 0 L,
        |u x t - v x| ≤ C * Real.exp (-(k * (Real.pi / L) ^ 2 * t))

end WantedExt.Analysis.HeatStationaryProfileWanted
