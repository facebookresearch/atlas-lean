/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.KLSBoundsLeeVempala2024Bound

/-!
# Consequences of the Lee–Vempala bound

We check eventual finiteness for individual laws and linear growth of the bound along
the sequence of dimensions given by fourth powers.
-/

open MeasureTheory MathlibExt.Probability.KLS MathlibExt.Probability.ThinShell

namespace MathlibExtTest.Probability.KLSBoundsLeeVempala2024Bound

example : ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∀ μ : Measure (EuclideanSpace ℝ (Fin n)),
    IsIsotropicLogConcave μ → inverseCheegerConstant μ < ⊤ := by
  obtain ⟨C, _, N, hN, h⟩ := leeVempala2024_bound
  refine ⟨N, hN, fun n hn μ hμ => ?_⟩
  exact ((inverseCheegerConstant_le_dimensional hμ).trans (h n hn)).trans_lt
    ENNReal.ofReal_lt_top

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    dimensionalKlsConstant (m ^ 4) ≤ ENNReal.ofReal (C * m) := by
  obtain ⟨C, hC, N, _, h⟩ := leeVempala2024_bound
  refine ⟨C, hC, N, fun m hm => ?_⟩
  have h₄ := h (m ^ 4) (hm.trans (Nat.le_self_pow (by decide) m))
  have he : Real.rpow ((m ^ 4 : ℕ) : ℝ) (1 / 4) = m := by
    rw [Nat.cast_pow, Real.rpow_eq_pow, ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  rwa [he] at h₄

end MathlibExtTest.Probability.KLSBoundsLeeVempala2024Bound
