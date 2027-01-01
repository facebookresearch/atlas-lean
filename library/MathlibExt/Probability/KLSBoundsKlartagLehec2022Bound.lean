/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLS
import MathlibExt.Probability.KLSBoundsKlsLeThinShellVarianceLogSquared
import MathlibExt.Probability.ThinShellBoundsKlartagLehec2025VarianceBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring

/-!
# The Klartag–Lehec polylogarithmic KLS bound

The uniform thin-shell variance bound and the squared comparison give a logarithmic
bound on the dimensional KLS constant. In dimensions at least three the logarithm
is at least one, so its fifth power also suffices.
-/

open MathlibExt.Probability.ThinShell

namespace MathlibExt.Probability.KLS

/-- **Klartag–Lehec polylogarithmic bound on the KLS constant.** There are a real $C > 0$ and an
integer $N \ge 3$ such that for every $n \ge N$ the dimensional KLS constant
$\psi_n \in [0, \infty]$ satisfies $\psi_n \le C (\log n)^5$.

Source: Klartag and Lehec, GAFA 32 (2022), 1134--1159;
optimizationproblems `constants/20c.md`, KL2022 row. -/
public theorem klartagLehec2022_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      dimensionalKlsConstant n ≤ ENNReal.ofReal (C * Real.rpow (Real.log n) 5) := by
  obtain ⟨C, hC, hK⟩ := kls_le_thinShell_variance_log_squared
  obtain ⟨D, hD, hV⟩ := klartagLehec2025_variance_bound
  have hvar := thinShellVarianceConstant_le_iff.mpr hV
  refine ⟨Real.sqrt (C * D), Real.sqrt_pos.mpr (mul_pos hC hD), 3, le_rfl, fun n hn => ?_⟩
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hn')
  have hs : dimensionalKlsConstant n ^ 2 ≤ ENNReal.ofReal (Real.sqrt (C * D) * Real.log n) ^ 2 := by
    have hl : 0 ≤ Real.log n := zero_le_one.trans hlog
    refine (hK n hn).trans ((mul_le_mul' le_rfl hvar).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
      mul_pow, Real.sq_sqrt (mul_pos hC hD).le]
    congr 1
    ring
  have hp := Real.rpow_le_rpow_of_exponent_le hlog (show (1 : ℝ) ≤ 5 by norm_num)
  rw [Real.rpow_one] at hp
  exact ((ENNReal.pow_le_pow_left_iff two_ne_zero).mp hs).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)))

end MathlibExt.Probability.KLS
