/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AACarmichaelGcdAaCarmichaelCountGeOfLeastPrimeInProgressionBound

namespace MathlibExtTest.NumberTheory
namespace AACarmichaelGcdAaCarmichaelCountGeOfLeastPrimeInProgressionBound

open MetaMathlibExt

variable
  (h : ∃ A : ℝ, 2 ≤ A ∧ ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℤ, Int.gcd b l = 1 →
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ b [ZMOD l] ∧ (p : ℝ) < l * Real.log l ^ A)

-- For the shift −1, the counted prime factors have gcd two after adding one.
example : ∀ᶠ X : ℝ in Filter.atTop,
    X ^ (1 - 3 * Real.log (Real.log (Real.log (Real.log X))) /
        Real.log (Real.log (Real.log X))) ≤
      ({n : ℕ | (n : ℝ) ≤ X ∧ IsAACarmichael (-1) n ∧
          n.primeFactors.gcd (fun p => (p : ℤ) + 1) = 2}.ncard : ℝ) := by
  simpa only [sub_neg_eq_add, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using
    aaCarmichael_count_ge_of_least_prime_in_progression_bound h (-1) 2 (by decide)
      (by decide) (by decide) 1 zero_lt_one

-- With shift zero and gcd one, a single prime factor cannot account for the gcd.
example (ε : ℝ) (hε : 0 < ε) : ∀ᶠ X : ℝ in Filter.atTop,
    X ^ (1 - (2 + ε) * Real.log (Real.log (Real.log (Real.log X))) /
        Real.log (Real.log (Real.log X))) ≤
      ({n : ℕ | (n : ℝ) ≤ X ∧ Squarefree n ∧ ¬ n.Prime}.ncard : ℝ) := by
  filter_upwards [aaCarmichael_count_ge_of_least_prime_in_progression_bound h 0 1
    (by decide) (by decide) (by decide) ε hε] with X hX
  refine hX.trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ?_))
  · rintro n ⟨hn, hAA, hg⟩
    refine ⟨hn, hAA.1, fun hp => ?_⟩
    rw [hp.primeFactors, Finset.gcd_singleton, sub_zero,
      Int.normalize_of_nonneg (Nat.cast_nonneg n)] at hg
    exact hp.ne_one (Int.natCast_inj.mp hg)
  · exact (Set.finite_Iic ⌊X⌋₊).subset fun n hn => Nat.le_floor hn.1

end AACarmichaelGcdAaCarmichaelCountGeOfLeastPrimeInProgressionBound
end MathlibExtTest.NumberTheory
