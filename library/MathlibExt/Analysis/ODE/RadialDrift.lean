/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Planar fields with radial drift at the unit circle

For a natural number `k`, `MathlibExt.Analysis.ODE.radialDriftField k` is the vector field of the
planar system $x' = y + (x^2 + y^2 - 1)^k x$, $y' = -x + (x^2 + y^2 - 1)^k y$ on `ℝ × ℝ`: the
clockwise rotation $(y, -x)$ plus the radial term $(x^2 + y^2 - 1)^k (x, y)$, which for $k \ge 1$
vanishes on the unit circle.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§8.4, Example 8.4.2,
  pp. 374–375)][lebl2026diffyqs]
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE

/-- **Planar field with radial drift at the unit circle.** For a natural number $k$, the vector
field on $\mathbb{R}^2$, with points written $(x, y)$, of the system
$$x' = y + (x^2 + y^2 - 1)^k x, \qquad y' = -x + (x^2 + y^2 - 1)^k y.$$
It is the clockwise rotation $(y, -x)$ plus the radial term $(x^2 + y^2 - 1)^k (x, y)$, which
for $k \ge 1$ vanishes on the unit circle $x^2 + y^2 = 1$.

Source: introduced here, for the two systems of [J. Lebl, *Notes on Diffy Qs: Differential
Equations for Engineers* (§8.4, Example 8.4.2, pp. 374–375)][lebl2026diffyqs], which are the
cases $k = 2$ and $k = 1$. -/
def radialDriftField (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 + (p.1 ^ 2 + p.2 ^ 2 - 1) ^ k * p.1, -p.1 + (p.1 ^ 2 + p.2 ^ 2 - 1) ^ k * p.2)

end MathlibExt.Analysis.ODE
