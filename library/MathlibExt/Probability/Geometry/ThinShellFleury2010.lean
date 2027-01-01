/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellWidth

/-!
# Fleury's thin-shell bound

There are a real $C > 0$ and a natural number $N \ge 3$ such that for every $n \ge N$ the
thin-shell width $\sigma_n$ of dimension $n$ satisfies $\sigma_n \le C n^{3/8}$
(`fleury2010_width_bound`).
-/

namespace MathlibExt.Probability.ThinShell

/-- **Fleury's thin-shell bound.** There are a real $C > 0$ and a natural number $N \ge 3$ such
that for every natural number $n \ge N$ the thin-shell width $\sigma_n \in [0, \infty]$ of
dimension $n$ satisfies $\sigma_n \le C n^{3/8}$.

Source: Fleury, J. Funct. Anal. 259 (2010), 832--841; catalogue `constants/20a.md`. -/
public theorem fleury2010_width_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      thinShellWidth n ≤ ENNReal.ofReal (C * Real.rpow (n : ℝ) (3 / 8)) := by
  -- Lee–Vempala's `σ_n ≤ C n^(1/4)` is stronger: `n^(1/4) ≤ n^(3/8)` for `n ≥ 1`.
  obtain ⟨C, hC, N, hN, h⟩ := leeVempala2017_width_bound
  refine ⟨C, hC, N, hN, fun n hn ↦ (h n hn).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  simp only [Real.rpow_eq_pow]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)) hC.le

end MathlibExt.Probability.ThinShell
