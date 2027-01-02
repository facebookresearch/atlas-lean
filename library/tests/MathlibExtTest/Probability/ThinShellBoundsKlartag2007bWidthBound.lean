/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ThinShellBoundsKlartag2007bWidthBound

/-!
# Tests for Klartag's power-law thin-shell bound

These examples specialize the bound to `ε = 1 / 10`, where it reads `σ_n ≤ C n ^ (1 / 2)`,
and show that the thin-shell width is finite in every large dimension.
-/

open MathlibExt.Probability.ThinShell
open scoped ENNReal

namespace MathlibExtTest.Probability.ThinShellBoundsKlartag2007bWidthBound

/-- With `ε = 1 / 10` the exponent is `1 / 2`. -/
example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    thinShellWidth n ≤ ENNReal.ofReal (C * Real.rpow (n : ℝ) (1 / 2)) := by
  obtain ⟨C, hC, N, hN, h⟩ := klartag2007b_width_bound (1 / 10) (by norm_num)
  refine ⟨C, hC, N, hN, fun n hn => ?_⟩
  have h' := h n hn
  norm_num at h' ⊢
  exact h'

/-- The thin-shell width is finite in every sufficiently large dimension. -/
example : ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → thinShellWidth n < ⊤ := by
  obtain ⟨C, -, N, hN, h⟩ := klartag2007b_width_bound 1 one_pos
  exact ⟨N, hN, fun n hn => (h n hn).trans_lt ENNReal.ofReal_lt_top⟩

end MathlibExtTest.Probability.ThinShellBoundsKlartag2007bWidthBound
