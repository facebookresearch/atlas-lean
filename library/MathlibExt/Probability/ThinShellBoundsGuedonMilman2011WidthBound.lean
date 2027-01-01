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
# The Guédon–Milman thin-shell bound

We prove `MathlibExt.Probability.ThinShell.guedonMilman2011_width_bound`: there are $C > 0$ and
$N \ge 3$ with $\sigma_n \le C n^{1/3}$ for all $n \ge N$, where $\sigma_n$ is the thin-shell
width. It follows from the stronger Lee–Vempala estimate $\sigma_n \le C n^{1/4}$
(`leeVempala2017_width_bound`), since $n^{1/4} \le n^{1/3}$ for every $n \ge 1$.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Probability.ThinShell

/-- **Guédon–Milman thin-shell bound.** There are a real $C > 0$ and a natural number $N \ge 3$
such that for every natural number $n \ge N$ the thin-shell width $\sigma_n \in [0, \infty]$ of
dimension $n$ satisfies $\sigma_n \le C n^{1/3}$.

Source: Guedon and Milman, GAFA 21 (2011), 1043--1068; catalogue `constants/20a.md`. -/
public theorem guedonMilman2011_width_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      thinShellWidth n ≤ ENNReal.ofReal (C * Real.rpow (n : ℝ) (1 / 3)) := by
  obtain ⟨C, hC, N, hN, h⟩ := leeVempala2017_width_bound
  refine ⟨C, hC, N, hN, fun n hn => (h n hn).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) hC.le

end MathlibExt.Probability.ThinShell
