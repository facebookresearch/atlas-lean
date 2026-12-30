/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.KLSBoundsKlsLeThinShellVarianceLogSquared

/-!
# Tests for the comparison of the KLS and thin-shell constants

The comparison is used when the thin-shell variance constant is finite, when a dimensional KLS
constant is infinite, and on the standard Gaussian law in dimension three.
-/

open MathlibExt.Probability.KLS MathlibExt.Probability.ThinShell ProbabilityTheory
open scoped ENNReal

namespace MathlibExtTest.Probability.KLSBoundsKlsLeThinShellVarianceLogSquared

-- A real bound `S` for the thin-shell constant bounds every KLS constant by `C √S log n`.
example : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ S : ℝ, 0 ≤ S →
    thinShellVarianceConstant ≤ ENNReal.ofReal S →
      dimensionalKlsConstant n ≤ ENNReal.ofReal (C * √S * Real.log n) := by
  obtain ⟨C, hC, h⟩ := kls_le_thinShell_variance_log_squared
  refine ⟨√C, Real.sqrt_pos.mpr hC, fun n hn S hS h1 => ?_⟩
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h2 : dimensionalKlsConstant n ^ 2 ≤ ENNReal.ofReal (√C * √S * Real.log n) ^ 2 := by
    refine (h n hn).trans ((mul_le_mul' le_rfl h1).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity), mul_pow,
      mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hS]
    congr 1
    ring
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp h2

-- An infinite KLS constant in some dimension `n ≥ 3` forces an infinite thin-shell constant.
example {n : ℕ} (hn : 3 ≤ n) (h : dimensionalKlsConstant n = ⊤) :
    thinShellVarianceConstant = ⊤ := by
  obtain ⟨C, -, hC⟩ := kls_le_thinShell_variance_log_squared
  by_contra h1
  have h2 := hC n hn
  rw [h, ENNReal.top_pow two_ne_zero, top_le_iff] at h2
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1 h2

-- The standard Gaussian law in dimension three has inverse Cheeger constant `√(π / 2)`.
example : ∃ C : ℝ, 0 < C ∧ ENNReal.ofReal √(Real.pi / 2) ^ 2 ≤
    ENNReal.ofReal (C * Real.log 3 ^ 2) * thinShellVarianceConstant := by
  obtain ⟨C, hC, h⟩ := kls_le_thinShell_variance_log_squared
  refine ⟨C, hC, le_trans ?_ (by exact_mod_cast h 3 le_rfl)⟩
  rw [← stdGaussian_inverseCheeger 3 (by norm_num)]
  exact pow_le_pow_left' (inverseCheegerConstant_le_dimensional
    (stdGaussian_isotropic_variance 3 (by norm_num)).1) 2

end MathlibExtTest.Probability.KLSBoundsKlsLeThinShellVarianceLogSquared
