/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

namespace WantedExt.ComputerScience.LimitingBooleanSaddleValueWanted

/-- **Value of the limiting Boolean saddle function at its first critical point.** For a real
parameter $\alpha \ge 1$, let $\phi_\alpha(z) = z/(1+z) - 2\alpha z^2/(1+z^2)$ for real $z > 0$, and
let $z_\alpha$ be the smallest positive real number with $\phi_\alpha'(z_\alpha) = 0$. Then
$\phi_\alpha(z_\alpha) = -\alpha + 1/2 + (1/2)\sqrt{2\alpha^2 - 10\alpha - 1 +
2(\alpha+2)\sqrt{\alpha(\alpha+2)}}$, where both square roots are the nonnegative real square roots.

Source: M. Bardet, J.-C. Faugère, B. Salvy, and P.-J. Spaenlehauer, "On the Complexity of Solving
Quadratic Boolean Systems", Journal of Complexity 29(1) (2013), DOI 10.1016/j.jco.2012.07.001,
arXiv:1112.6263v2, Section 3.2, proof of Proposition 7, resultant computation following equation
(9), p. 11. -/
public theorem_wanted limiting_boolean_saddle_value_at_first_critical_point
    (α : ℝ) (hα : 1 ≤ α) (z : ℝ) (hz : 0 < z)
    (hcrit : deriv (fun t => t / (1 + t) - 2 * α * t ^ 2 / (1 + t ^ 2)) z = 0)
    (hmin : ∀ w : ℝ, 0 < w →
      deriv (fun t => t / (1 + t) - 2 * α * t ^ 2 / (1 + t ^ 2)) w = 0 → z ≤ w) :
    (fun t => t / (1 + t) - 2 * α * t ^ 2 / (1 + t ^ 2)) z =
      -α + 1 / 2 + 1 / 2 * Real.sqrt (2 * α ^ 2 - 10 * α - 1 +
        2 * (α + 2) * Real.sqrt (α * (α + 2)))

end WantedExt.ComputerScience.LimitingBooleanSaddleValueWanted
