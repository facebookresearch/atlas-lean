/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The contour error kernel of the trapezoidal rule

For a positive integer `n`, Javed and Trefethen write the error of the `n`-point composite
trapezoidal rule on `[0, 1]` as a contour integral of the integrand against the kernel
`S_n(z) = (2i)⁻¹ cot(π n z) - u(z)`, where `u` is `-1/2` on the upper half-plane and `1/2` on
the lower half-plane. This module defines `S_n` (`TrapezoidalContour.errorKernel`) on all of
`ℂ`; the source uses it only off the real axis.

## References

* [M. Javed and L. N. Trefethen, *A trapezoidal rule error bound unifying the Euler–Maclaurin
  formula and geometric convergence for periodic functions*
  (§4, (4.3)–(4.5), pp. 4–5)][javed2014trapezoidal]
-/

@[expose] public section

open Complex
open scoped Real

namespace MathlibExt.Analysis.Numerical.TrapezoidalContour

/-- The trapezoidal contour error kernel: for a natural number $n$ and $z \in \mathbb{C}$,

$$
u(z) =
\begin{cases}
-\tfrac12, & \operatorname{Im} z > 0,\\
+\tfrac12, & \operatorname{Im} z < 0,\\
0, & \operatorname{Im} z = 0,
\end{cases}
\qquad
S_n(z) = \frac{1}{2i}\cot(\pi n z) - u(z),
$$

where $i$ is the imaginary unit and $\cot z = \cos z / \sin z$ is the complex cotangent.

The source takes $n \ge 1$ and $\operatorname{Im} z \ne 0$, and defines $u$ and $S_n$ only off
the real axis. At the other arguments the value is this definition's convention: $u$ is $0$ on
the real axis, and the quotient $\cos z / \sin z$ is $0$ where $\sin z = 0$, so that $S_0 = -u$.

Source: [M. Javed and L. N. Trefethen, *A trapezoidal rule error bound unifying the
Euler–Maclaurin formula and geometric convergence for periodic functions*
(§1, (1.2), p. 1, for the positive integer $n$; §4, (4.3), p. 4, for $u$, and the definition
of $S$ right after (4.4), p. 5)][javed2014trapezoidal]. -/
noncomputable def errorKernel (n : ℕ) (z : ℂ) : ℂ :=
  (2 * I)⁻¹ * cot (π * n * z) - if 0 < z.im then -(1 / 2) else if z.im < 0 then 1 / 2 else 0

end MathlibExt.Analysis.Numerical.TrapezoidalContour
