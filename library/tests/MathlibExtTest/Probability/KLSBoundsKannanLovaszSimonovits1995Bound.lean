/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.KLSBoundsKannanLovaszSimonovits1995Bound

open scoped ENNReal

namespace MathlibExtTest.Probability.KLSBoundsKannanLovaszSimonovits1995Bound

open MathlibExt.Probability.KLS

example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ m : ℕ, N ≤ m →
    dimensionalKlsConstant (m * m) ≤ ENNReal.ofReal (C * m) := by
  obtain ⟨C, hC, N, hN, hbound⟩ := kannanLovaszSimonovits1995_bound
  refine ⟨C, hC, N, hN, fun m hm ↦ ?_⟩
  have hm₁ : 1 ≤ m := by omega
  have h := hbound (m * m) (hm.trans (by simpa using Nat.mul_le_mul_left m hm₁))
  simpa only [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg m)] using h

end MathlibExtTest.Probability.KLSBoundsKannanLovaszSimonovits1995Bound
