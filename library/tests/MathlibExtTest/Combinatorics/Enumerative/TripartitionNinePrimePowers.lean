/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TripartitionNinePrimePowers

/-! # Multiples of three and the excluded multiples of five

For `p = 5` and `α = 0`, the index in the corollary is `45 * n + 28`. The free parameter
can be a multiple of three. In contrast, allowing multiples of five would introduce an
infinite family of odd counts, at triangular indices.
-/

namespace MetaMathlibExt.TripartitionNinePrimePowersTest

example (k : ℕ) : 24 ∣ tripleRegularPartitionCount 2 (675 * k + 163) := by
  have h := tripleTwo_nine_primePower_mod_twentyFour 5 (15 * k + 3) 0
    (by decide) (by decide) (by decide) (by omega)
  rw [Nat.modEq_zero_iff_dvd] at h
  change 24 ∣ tripleRegularPartitionCount 2 (45 * (15 * k + 3) + 28) at h
  rwa [show 45 * (15 * k + 3) + 28 = 675 * k + 163 by ring] at h

-- Taking n = 5(2k²+k) instead gives the triangular index with parameter 30k+7.
example (k : ℕ) : tripleRegularPartitionCount 2 (45 * (5 * (2 * k ^ 2 + k)) + 28) % 2 = 1 := by
  apply (tripleTwo_odd_iff_triangular _).mpr
  refine ⟨30 * k + 7, ?_⟩
  have twice : (30 * k + 7) * (30 * k + 7 + 1) = 2 * (45 * (5 * (2 * k ^ 2 + k)) + 28) := by ring
  rw [twice, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

end MetaMathlibExt.TripartitionNinePrimePowersTest
