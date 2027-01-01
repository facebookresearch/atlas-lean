/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The regular spherical Bessel profile of integer order

For an integer $\ell \ge 0$ this module defines the spherical Bessel equation
$s^2 F''(s) + 2 s F'(s) + (s^2 - \ell(\ell + 1)) F(s) = 0$ in the positive argument $s$, and the
first-kind spherical Bessel function $j_\ell(s) = \sqrt{\pi / (2 s)}\, J_{\ell + 1/2}(s)$, with
$J$ main's Bessel function of the first kind `MetaMathlibExt.besselJ`.

## Main definitions

* `IsSphericalBesselSolution`: the spherical Bessel equation of order $\ell$ on $s > 0$.
* `sphericalBesselJ`: the first-kind spherical Bessel function $j_\ell$.

## References

* [Gerald Teschl, *Mathematical Methods in Quantum Mechanics* ((10.56), printed p. 267, for the
  normalization)][teschl2014mathematical] (not read; unverified)
* [Victor Ivrii, *Partial Differential Equations* (§8.1.4, p. 274, (8.1.20) at unit spectral
  parameter and the paragraph identifying the first- and second-kind spherical Bessel
  solutions)][ivrii2021pde] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Analysis.SpecialFunctions.SphericalBessel

open MetaMathlibExt

/-- **The spherical Bessel equation.** For an integer $\ell \ge 0$, the spherical Bessel equation
in the positive, dimensionless argument $s$ is

$$
s^2 F''(s) + 2 s F'(s) + \bigl(s^2 - \ell(\ell + 1)\bigr) F(s) = 0.
$$

A function $F$ solves it when, at every $s > 0$, $F$ and its derivative $F'$ are differentiable
at $s$ and the equation holds there; the primes denote differentiation in $s$.

Here $F$ is a function of a real variable with complex values, so that the complex-valued
first-kind function `sphericalBesselJ` can be tested against the equation; its values at $s \le 0$
play no role.

Source: as defined on the repository page `graph/roadmap/Analysis/special-functions/`
`bessel-functions/spherical-bessel-modes-in-a-ball/`
`regular-spherical-bessel-profile-of-integer-order.md`, which credits [Victor Ivrii, *Partial
Differential Equations* (§8.1.4, p. 274, (8.1.20) at unit spectral parameter and the paragraph
identifying the first- and second-kind spherical Bessel solutions)][ivrii2021pde] (not read;
unverified). -/
def IsSphericalBesselSolution (ℓ : ℕ) (F : ℝ → ℂ) : Prop :=
  ∀ s : ℝ, 0 < s →
    DifferentiableAt ℝ F s ∧ DifferentiableAt ℝ (deriv F) s ∧
      (s : ℂ) ^ 2 * deriv (deriv F) s + 2 * s * deriv F s +
        ((s : ℂ) ^ 2 - ℓ * (ℓ + 1)) * F s = 0

/-- **Regular spherical Bessel function of the first kind.** For an integer $\ell \ge 0$, the
first-kind spherical Bessel function is normalized by

$$
j_\ell(s) = \sqrt{\frac{\pi}{2 s}}\, J_{\ell + 1/2}(s), \qquad s > 0,
$$

where $J_\nu$ is the Bessel function of the first kind.

Here $J_\nu$ is main's complex-valued `MetaMathlibExt.besselJ` at the real argument $s$, so
$j_\ell$ is complex-valued. The page defines $j_\ell$ only for $s > 0$; for $s \le 0$ the value
is a junk value.

Source: as defined on the repository page `graph/roadmap/Analysis/special-functions/`
`bessel-functions/spherical-bessel-modes-in-a-ball/`
`regular-spherical-bessel-profile-of-integer-order.md`, which credits [Gerald Teschl, *Mathematical
Methods in Quantum Mechanics* ((10.56), printed p. 267, for the
normalization)][teschl2014mathematical] (not read; unverified). -/
noncomputable def sphericalBesselJ (ℓ : ℕ) (s : ℝ) : ℂ :=
  (Real.sqrt (Real.pi / (2 * s)) : ℂ) * besselJ ((ℓ : ℝ) + 1 / 2) (s : ℂ)

end MathlibExt.Analysis.SpecialFunctions.SphericalBessel
