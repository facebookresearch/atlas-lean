/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Instances.Matrix

/-!
# Power of a complex variable with a matrix exponent

For a complex square matrix $M$ and a complex number $z$ outside the nonpositive real axis, the
power of $z$ with exponent $M$ is $z^M = \exp((\log z) M)$, where $\exp$ is the exponential of a
square matrix and $\log$ is the principal logarithm, whose imaginary part lies strictly between
$-\pi$ and $\pi$ at such $z$.

## Main definitions

* `MathlibExt.Analysis.Complex.MatrixExponentPower.matrixCpow`: the power $z^M$.

## Implementation notes

The complex numbers outside the nonpositive real axis form Mathlib's slit plane
`Complex.slitPlane`, the set of $z$ with $\operatorname{Re} z > 0$ or $\operatorname{Im} z \ne 0$;
the power takes its argument $z$ there, so it is defined at exactly those $z$. The logarithm is
Mathlib's principal logarithm `Complex.log`, whose imaginary part is the argument of $z$, and the
exponential is Mathlib's `NormedSpace.exp` on the algebra of complex $n \times n$ matrices.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§4.3, p. 132,
  (4.88)–(4.90))][teschl2012ode] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex.MatrixExponentPower

/-- **Power of a complex variable with a matrix exponent.** For a complex square matrix $M$ of
size $n$ and a complex number $z$ outside the nonpositive real axis, the power of $z$ with
exponent $M$ is $z^M = \exp((\log z) M)$, where $\exp$ is the exponential of a square matrix and
$\log$ is the principal logarithm, whose imaginary part lies strictly between $-\pi$ and $\pi$ at
such $z$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§4.3, p. 132,
(4.88)–(4.90))][teschl2012ode] (not read; unverified). -/
noncomputable def matrixCpow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : Complex.slitPlane) :
    Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp (Complex.log z • M)

end MathlibExt.Analysis.Complex.MatrixExponentPower
