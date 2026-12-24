/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRCyclePermEGFCycleCountEq

/-! # Tests for the generating function of a fixed number of equal-length cycles -/

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianRCyclePermEGFCycleCountEq

open MetaMathlibExt PowerSeries

-- Only the empty permutation contributes when there are no cycles.
example (x : ℚ) (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (fun n σ => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = 0) x 1 =
      1 := by
  rw [(rCyclePermEGF_cycleCount_eq x r 0 hr).1]
  simp

-- Each of the three pairings of four points has two excedances, so at x = 3 the
-- coefficient is 3 * 3² / 4! = 9/8. All other degrees vanish.
example (n : ℕ) :
    coeff n (permExcedanceCycleEGF
      (fun m σ => IsRCyclePerm 2 m σ ∧ cycleQuotientCount σ = 2) (3 : ℚ) 1) =
      if n = 4 then 9 / 8 else 0 := by
  have he : ∀ σ : Equiv.Perm (Fin (2 - 1)), excedanceCount (2 - 1) σ = 0 := by decide
  rw [(rCyclePermEGF_cycleCount_eq (3 : ℚ) 2 2 (by decide)).1, coeff_smul, mul_pow,
    ← map_pow, ← pow_mul, coeff_C_mul_X_pow]
  split <;> norm_num [he, Nat.factorial, Fintype.card_perm, smul_eq_mul]

-- For one cycle the divided power recovers the given logarithm itself.
example (x : ℚ) (r : ℕ) (hr : 2 ≤ r) (L : PowerSeries ℚ) (hL0 : constantCoeff L = 0)
    (hL : subst L (exp ℚ) = permExcedanceCycleEGF (IsRCyclePerm r) x 1) :
    permExcedanceCycleEGF (fun n σ => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = 1) x 1 =
      L := by
  simpa using (rCyclePermEGF_cycleCount_eq x r 1 hr).2 L hL0 hL

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianRCyclePermEGFCycleCountEq
