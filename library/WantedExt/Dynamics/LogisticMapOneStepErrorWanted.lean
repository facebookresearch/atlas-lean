/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliers

@[expose] public section

namespace MathlibExt.Dynamics.LogisticMapOneStepErrorWanted

open MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted

/-- **One-step error at the positive logistic fixed point.** For real $1 < r \le 3$, let
$f_r(x) = rx(1-x)$ and $p = 1 - 1/r$. For every $x \in [0,1]$ with $x \ne p$, the signed
error satisfies $(f_r(x)-p)/(x-p) = 1-rx$. If $r \le 2$, then $|1-rx| < 1$ for every
$x \in (0,1)$. If $2 < r$, then for every $x \in (0,1)$, $|1-rx| < 1$ if and only if
$x < 2/r$, so the part of $(0,1)$ where the factor has absolute value less than one is
$(0,2/r)$.

Source: Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*,
AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.1,
equation (11.3), p. 292, and the first paragraph on p. 293. -/
public theorem_wanted one_step_error (r : ℝ) (hr1 : 1 < r) (hr3 : r ≤ 3) :
    let p : ℝ := 1 - 1 / r
    (∀ (x : ℝ), x ∈ Set.Icc 0 1 → x ≠ p →
      (logisticMap r x - p) / (x - p) = 1 - r * x) ∧
    (r ≤ 2 → ∀ (x : ℝ), x ∈ Set.Ioo 0 1 → |1 - r * x| < 1) ∧
    (2 < r → ∀ (x : ℝ), x ∈ Set.Ioo 0 1 → (|1 - r * x| < 1 ↔ x < 2 / r))

end MathlibExt.Dynamics.LogisticMapOneStepErrorWanted
