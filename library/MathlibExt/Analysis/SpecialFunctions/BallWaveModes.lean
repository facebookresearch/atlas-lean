/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import MathlibExt.Analysis.Fourier.HalfSpaceLaplaceDecayEstimate

/-!
# Separated waves in a ball and their wall conditions

Fix a radius $a > 0$ and a wave speed $c > 0$. A classical product mode in the ball
$|x| < a$ of Euclidean three-space is a nonzero solution $u(t, x) = T(t) v(x)$ of the wave
equation $u_{tt} = c^2 \Delta u$ for $|x| < a$ and every real $t$, with $T$ twice continuously
differentiable on $\mathbb{R}$ and $v$ twice continuously differentiable up to the closed ball.
On the wall $|x| = a$, the homogeneous Dirichlet condition asks $u = 0$, and the homogeneous
Neumann condition asks that the radial derivative $\partial_r u$, taken from inside the ball along
a radius, vanish.

## Main definitions

* `MathlibExt.Analysis.SpecialFunctions.BallWaveModes.IsBallProductMode`: a classical product
  mode $u(t, x) = T(t) v(x)$ of $u_{tt} = c^2 \Delta u$ in the ball of radius $a$.
* `MathlibExt.Analysis.SpecialFunctions.BallWaveModes.DirichletWall`: $u = 0$ on the sphere
  $|x| = a$ at every time.
* `MathlibExt.Analysis.SpecialFunctions.BallWaveModes.NeumannWall`: $\partial_r u = 0$ on the
  sphere $|x| = a$ at every time, the radial derivative taken from inside the ball.

## Conventions

* Points of space are elements of `R3 = EuclideanSpace ℝ (Fin 3)`, and $|x|$ is the Euclidean
  norm. The ball and the sphere are centred at the origin.
* $\Delta$ is Mathlib's Laplacian `InnerProductSpace.laplacian`, the sum of the second
  derivatives along an orthonormal basis; along the standard basis it is
  $v_{x_1x_1} + v_{x_2x_2} + v_{x_3x_3}$.
* Twice continuous differentiability up to the closed ball is `ContDiffOn ℝ 2` on the closed
  ball.
* The radial derivative at a point $x$ with $|x| = a$ is the derivative at $r = a$ of
  $r \mapsto u(t, (r / a) x)$ within $[0, a]$, the radius from the centre to $x$.

## References

* [V. Ivrii, *Partial Differential Equations*][ivrii2021pde]
-/

@[expose] public section

namespace MathlibExt.Analysis.SpecialFunctions.BallWaveModes

open Metric Set
open scoped Laplacian
open MathlibExt.Analysis.Fourier.HalfSpaceLaplaceDecayEstimateWanted (R3)

/-- **Classical product mode of the wave equation in a ball.** Let $a, c \in \mathbb{R}$,
$T : \mathbb{R} \to \mathbb{R}$ and $v : \mathbb{R}^3 \to \mathbb{R}$. The product
$u(t, x) = T(t) v(x)$ is a classical product mode in the three-dimensional ball of radius $a$
with wave speed $c$ when

- the radius $a$ and the speed $c$ are positive;
- $T$ is twice continuously differentiable on $\mathbb{R}$;
- $v$ is twice continuously differentiable up to the closed ball $|x| \le a$;
- $u_{tt} = c^2 \Delta u$ at every point $(t, x)$ with $t \in \mathbb{R}$ and $|x| < a$, where
  $u_{tt}$ is the second derivative of $s \mapsto u(s, x)$ at $t$ and $\Delta u$ is the Laplacian of
  $y \mapsto u(t, y)$ at $x$;
- $u$ is nonzero: $T(t) v(x) \ne 0$ for some $t \in \mathbb{R}$ and some $|x| \le a$.

Source: [V. Ivrii, *Partial Differential Equations* (§8.1.4, pp. 273–274)][ivrii2021pde]. -/
structure IsBallProductMode (a c : ℝ) (T : ℝ → ℝ) (v : R3 → ℝ) : Prop where
  /-- The radius of the ball is positive. -/
  radius_pos : 0 < a
  /-- The wave speed is positive. -/
  speed_pos : 0 < c
  /-- The time factor is twice continuously differentiable on the real line. -/
  contDiff_time : ContDiff ℝ 2 T
  /-- The space factor is twice continuously differentiable up to the closed ball. -/
  contDiffOn_space : ContDiffOn ℝ 2 v (closedBall 0 a)
  /-- The product satisfies the wave equation $u_{tt} = c^2 \Delta u$ in the open ball, at every
  time. -/
  wave : ∀ t : ℝ, ∀ x ∈ ball (0 : R3) a,
    deriv (deriv fun s => T s * v x) t = c ^ 2 * Δ (fun y => T t * v y) x
  /-- The product is not identically zero on the closed ball. -/
  ne_zero : ∃ t : ℝ, ∃ x ∈ closedBall (0 : R3) a, T t * v x ≠ 0

/-- **Homogeneous Dirichlet wall condition on a sphere.** Let $a \in \mathbb{R}$ and
$u : \mathbb{R} \times \mathbb{R}^3 \to \mathbb{R}$, written as a function of $t$ and then of $x$.
The function $u$ satisfies the homogeneous Dirichlet wall condition on the sphere $|x| = a$ when
$u(t, x) = 0$ for every $t \in \mathbb{R}$ and every $x$ with $|x| = a$.

Source: [V. Ivrii, *Partial Differential Equations* (§8.1.4, pp. 273–274)][ivrii2021pde]. -/
def DirichletWall (a : ℝ) (u : ℝ → R3 → ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ sphere (0 : R3) a, u t x = 0

/-- **Homogeneous Neumann wall condition on a sphere.** Let $a \in \mathbb{R}$ and
$u : \mathbb{R} \times \mathbb{R}^3 \to \mathbb{R}$, written as a function of $t$ and then of $x$.
The function $u$ satisfies the homogeneous Neumann wall condition on the sphere $|x| = a$ when, for
every $t \in \mathbb{R}$ and every $x$ with $|x| = a$, the radial derivative $\partial_r u(t, x)$,
taken from inside along the radius from the centre to $x$, exists and is $0$: the function
$r \mapsto u(t, (r / a) x)$ has derivative $0$ at $r = a$ within the interval $[0, a]$.

Source: [V. Ivrii, *Partial Differential Equations* (§8.1.4, pp. 273–274)][ivrii2021pde]. -/
def NeumannWall (a : ℝ) (u : ℝ → R3 → ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ sphere (0 : R3) a,
    HasDerivWithinAt (fun r : ℝ => u t ((r / a) • x)) 0 (Icc 0 a) a

end MathlibExt.Analysis.SpecialFunctions.BallWaveModes
