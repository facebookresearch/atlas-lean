/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.IntegralCurve.Maximal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orbits and half-orbits of an autonomous equation

The orbit of a point under an autonomous equation $u' = f(u)$ on an open set
$M \subseteq \mathbb{R}^n$ is the image of its maximal solution, and the forward and backward
half-orbits are the images of the positive and the negative times.

## Main definitions

* `MathlibExt.Dynamics.AutonomousVectorField.orbit`: the orbit of a point.
* `MathlibExt.Dynamics.AutonomousVectorField.forwardHalfOrbit`,
  `MathlibExt.Dynamics.AutonomousVectorField.backwardHalfOrbit`: the two half-orbits.

## Implementation notes

The open set $M$ is `M : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))`, a manifold modelled on
`EuclideanSpace ℝ (Fin n)`, and $f$ is a function on `EuclideanSpace ℝ (Fin n)` of which only the
values on $M$ are used; as a vector field on $M$ it is `fun y : M ↦ f y`. The maximal solution
$u_x$ and its interval $I_x$ are main's `maximalMIntegralCurve` and
`maximalMIntegralCurveDomain` for this field. The curve takes the value $x$ at $0$
(`maximalMIntegralCurve_zero`), and its domain is open and order-connected
(`isOpen_maximalMIntegralCurveDomain`, `ordConnected_maximalMIntegralCurveDomain`). For a `C¹`
field the domain contains $0$, the curve solves the equation on it and every solution through $x$
on an open interval containing $0$ lives inside it and agrees with it
(`zero_mem_maximalMIntegralCurveDomain_of_contMDiffAt`, `isMIntegralCurveOn_maximalMIntegralCurve`,
`subset_maximalMIntegralCurveDomain`, `eqOn_maximalMIntegralCurve`). The orbits are sets of points
of `EuclideanSpace ℝ (Fin n)`: the points of the curve in $M$ are taken with their coercion to
the ambient space.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§6.2, (6.7)–(6.9),
  pp. 188–189; §6.3, (6.15)–(6.16), p. 192) (not read; unverified)][teschl2012ode]
-/

@[expose] public section

open Set TopologicalSpace
open scoped Manifold

namespace MathlibExt.Dynamics.AutonomousVectorField

variable {n : ℕ}

/-- **Orbits and half-orbits of an autonomous equation.** Let $M \subseteq \mathbb{R}^n$ be open
and let $f : M \to \mathbb{R}^n$ be $C^1$. For $x \in M$, write $u_x : I_x \to M$ for the maximal
solution of $u_x' = f(u_x)$ with $u_x(0) = x$. Its *orbit* $\gamma(x)$ is the image $u_x(I_x)$. Its
forward and backward *half-orbits* are respectively
$$\gamma_+(x) = \{u_x(t) : t \in I_x,\ t > 0\}, \qquad
\gamma_-(x) = \{u_x(t) : t \in I_x,\ t < 0\}.$$
The definitions do not use that $f$ is $C^1$, and only the values of $f$ on $M$ matter.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§6.2, (6.7)–(6.9),
pp. 188–189; §6.3, (6.15)–(6.16), p. 192) (not read; unverified)][teschl2012ode]. -/
noncomputable def orbit (M : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : M) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (fun t ↦ ((maximalMIntegralCurve (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M)
      (fun y : M ↦ (f y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)) x t : M) :
      EuclideanSpace ℝ (Fin n))) ''
    maximalMIntegralCurveDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M)
      (fun y : M ↦ (f y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)) x

-- The forward half-orbit of `x`: the points of the maximal solution at positive times.
@[nolint docBlame]
noncomputable def forwardHalfOrbit (M : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : M) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (fun t ↦ ((maximalMIntegralCurve (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M)
      (fun y : M ↦ (f y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)) x t : M) :
      EuclideanSpace ℝ (Fin n))) ''
    (maximalMIntegralCurveDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M)
      (fun y : M ↦ (f y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)) x ∩ Ioi 0)

-- The backward half-orbit of `x`: the points of the maximal solution at negative times.
@[nolint docBlame]
noncomputable def backwardHalfOrbit (M : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : M) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (fun t ↦ ((maximalMIntegralCurve (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M)
      (fun y : M ↦ (f y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)) x t : M) :
      EuclideanSpace ℝ (Fin n))) ''
    (maximalMIntegralCurveDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M)
      (fun y : M ↦ (f y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)) x ∩ Iio 0)

end MathlibExt.Dynamics.AutonomousVectorField
