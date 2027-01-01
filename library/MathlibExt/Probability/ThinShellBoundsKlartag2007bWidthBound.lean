/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellCubeBound
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Uniform
public import MathlibExt.Probability.ThinShellBoundsUniformCubeIsotropicVariance

import MathlibExt.Probability.Geometry.ThinShellWidth

/-!
# Klartag's power-law thin-shell bound

We prove `MathlibExt.Probability.ThinShell.klartag2007b_width_bound`: for every `ε > 0` the
thin-shell width satisfies `σ_n ≤ C n ^ (2 / 5 + ε)` for all large `n`.

The proof deduces it from the stronger Lee–Vempala estimate `σ_n ≤ C n ^ (1 / 4)`,
`MathlibExt.Probability.ThinShell.leeVempala2017_width_bound`, since
`n ^ (1 / 4) ≤ n ^ (2 / 5 + ε)` for every `n ≥ 1`. That estimate is proved, with the explicit
constant `C = 1000`, in the imported module `MathlibExt.Probability.Geometry.ThinShellWidth`.

Reference: B. Klartag, *Power-law estimates for the central limit theorem for convex sets*,
J. Funct. Anal. 245 (2007), 284--310 (not read; unverified).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Probability.ThinShell

/-- **Klartag's power-law thin-shell bound.** For every $\varepsilon > 0$ there are a constant
$C > 0$ and an integer $N \ge 3$ such that for every dimension $n \ge N$ the thin-shell width
$\sigma_n \in [0, \infty]$ satisfies $\sigma_n \le C n^{2/5 + \varepsilon}$. Here $\sigma_n$ is
the square root of the supremum of $\mathbb{E}\,(|X| - \sqrt{n})^2$ over isotropic log-concave
random vectors $X$ in $\mathbb{R}^n$.

Source: Klartag, J. Funct. Anal. 245 (2007), 284--310; catalogue `constants/20a.md`. -/
public theorem klartag2007b_width_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      thinShellWidth n ≤ ENNReal.ofReal (C * Real.rpow (n : ℝ) (2 / 5 + ε))
    := by
  intro ε hε
  obtain ⟨C, hC, N, hN, h⟩ := leeVempala2017_width_bound
  refine ⟨C, hC, N, hN, fun n hn => (h n hn).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hC.le

end MathlibExt.Probability.ThinShell
