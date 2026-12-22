/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteMultipleZetaLevelExistsOddNotDvdBernoulliNumLe

/-!
# Tests for the small odd Bernoulli index bound
-/

namespace MetaMathlibExt

-- The smallest permitted prime exercises the branch with residue three modulo four.
example : ∃ k, Odd k ∧ 3 ≤ k ∧ ¬ (11 : ℤ) ∣ (bernoulli' (11 - k)).num ∧ k ≤ 3 := by
  simpa using exists_odd_not_dvd_bernoulli_num_le (p := 11) (by decide) (by decide)

-- Residue one modulo four gives the larger of the two bounds.
example : ∃ k, Odd k ∧ 3 ≤ k ∧ ¬ (13 : ℤ) ∣ (bernoulli' (13 - k)).num ∧ k ≤ 5 := by
  simpa using exists_odd_not_dvd_bernoulli_num_le (p := 13) (by decide) (by decide)

-- This prime is exceptional in the coefficient comparison used in the proof.
example : ∃ k, Odd k ∧ 3 ≤ k ∧ ¬ (23 : ℤ) ∣ (bernoulli' (23 - k)).num ∧ k ≤ 9 := by
  simpa using exists_odd_not_dvd_bernoulli_num_le (p := 23) (by decide) (by decide)

-- At the smallest prime, the lower and upper bounds determine the witness uniquely.
example : ¬ (11 : ℤ) ∣ (bernoulli' 8).num := by
  obtain ⟨k, _, hk3, hknum, hkle⟩ :=
    exists_odd_not_dvd_bernoulli_num_le (p := 11) (by decide) (by decide)
  have hk : k = 3 := by
    norm_num at hkle
    omega
  simpa [hk] using hknum

-- The general argument applies to both residue classes beyond the small cases.
example : ∃ k, Odd k ∧ 3 ≤ k ∧ ¬ (17 : ℤ) ∣ (bernoulli' (17 - k)).num ∧ k ≤ 7 := by
  simpa using exists_odd_not_dvd_bernoulli_num_le (p := 17) (by decide) (by decide)

example : ∃ k, Odd k ∧ 3 ≤ k ∧ ¬ (19 : ℤ) ∣ (bernoulli' (19 - k)).num ∧ k ≤ 7 := by
  simpa using exists_odd_not_dvd_bernoulli_num_le (p := 19) (by decide) (by decide)

end MetaMathlibExt
