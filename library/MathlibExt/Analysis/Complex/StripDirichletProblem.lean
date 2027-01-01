/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dirichlet traces on a horizontal strip

The horizontal strip of height `b` is the set of points `(x, y)` of the plane with `0 < y < b`.
A solution of its Dirichlet problem with lower data `g` and upper data `h` is a function harmonic
in the strip whose values tend to `g x` at the point `(x, 0)` and to `h x` at the point `(x, b)`
from inside the strip.

## Main definitions

* `MathlibExt.Analysis.Complex.SolvesStripDirichletProblem`: `u` solves the Dirichlet problem on
  the strip of height `b` with lower data `g` and upper data `h`.
* `MathlibExt.Analysis.Complex.tangentialTransform`: the Fourier transform in `x` of the slice of
  `u` at height `y`, `(2π)⁻¹ ∫ u (x, y) e^{-i x ξ} dx`.

## Implementation notes

The plane is `ℂ`, the point `(x, y)` being `x + y i`, and the strip is
`{z : ℂ | 0 < z.im ∧ z.im < b}`. Harmonic means twice continuously differentiable with vanishing
Laplacian `u_xx + u_yy` near each point of the strip (`InnerProductSpace.HarmonicOnNhd`). The
boundary values are limits from inside the strip at each boundary point: `u` tends to `g x` along
the neighbourhoods of the point `x` within the strip, and to `h x` along those of `x + b i`. The
definition takes any real `b`; the problem is posed for `b > 0`. The tangential transform is a
Bochner integral, equal to `0` when the slice is not integrable.

## References

* [V. Ivrii, *Partial Differential Equations* (§5.3.5, (5.3.26)–(5.3.30), p. 202;
  §5.1.2, Definition 5.1.1(a), p. 177) (not read; unverified)][ivrii2021pde]
-/

@[expose] public section

open Filter Topology Complex MeasureTheory

namespace MathlibExt.Analysis.Complex

/-- **Dirichlet traces on a horizontal strip.** Fix $b > 0$. The strip is the planar domain
$S_b = \{(x, y) : x \in \mathbb R,\ 0 < y < b\}$. Its Dirichlet problem asks for a harmonic
function in $S_b$ with prescribed boundary values $g$ on the lower line and $h$ on the upper line:

$$u_{xx} + u_{yy} = 0, \qquad u(x, 0) = g(x), \quad u(x, b) = h(x).$$

These values are traces from inside the strip. The tangential transform acts in $x$, leaving $y$
unchanged. For an integrable slice the convention is
$U(\xi, y) = (2\pi)^{-1} \int_{\mathbb R} u(x, y) e^{-ix\xi} \, dx$; write $G(\xi)$ and
$H(\xi)$ for the lower and upper transforms in the same convention. When the tangential transforms
and boundary traces are defined and commute, the transformed boundary conditions are
$U(\xi, 0) = G(\xi)$ and $U(\xi, b) = H(\xi)$. Here $u$ solves the Dirichlet problem: it is
harmonic in $S_b$, and as a point of $S_b$ tends to $(x, 0)$ or to $(x, b)$, the value of $u$ there
tends to $g(x)$ or to $h(x)$. The definition takes any real $b$.

Source: [V. Ivrii, *Partial Differential Equations* (§5.3.5, (5.3.26)–(5.3.30), p. 202;
§5.1.2, Definition 5.1.1(a), p. 177) (not read; unverified)][ivrii2021pde]. -/
def SolvesStripDirichletProblem (b : ℝ) (g h : ℝ → ℝ) (u : ℂ → ℝ) : Prop :=
  InnerProductSpace.HarmonicOnNhd u {z : ℂ | 0 < z.im ∧ z.im < b} ∧
    ∀ x : ℝ, Tendsto u (𝓝[{z : ℂ | 0 < z.im ∧ z.im < b}] (x : ℂ)) (𝓝 (g x)) ∧
      Tendsto u (𝓝[{z : ℂ | 0 < z.im ∧ z.im < b}] ((x : ℂ) + b * I)) (𝓝 (h x))

-- The tangential transform `U (ξ, y) = (2π)⁻¹ ∫ u (x, y) e^{-i x ξ} dx` of `u` at height `y`.
@[nolint docBlame]
noncomputable def tangentialTransform (u : ℂ → ℝ) (y ξ : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, (u ((x : ℂ) + y * I) : ℂ) * Complex.exp (-(x * ξ : ℂ) * I)

end MathlibExt.Analysis.Complex
