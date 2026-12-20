/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.NumberTheory.CoveringSystem.MinFive

/-! # Tests for covering systems with minimum modulus five -/

namespace MathlibExtTest.CoveringSystem.MinFive

open MetaMathlibExt

-- Even a proper subset of the divisors of 1260 cannot give such a cover.
example (C : Finset (ℤ × ℕ)) (hd : Set.InjOn Prod.snd (C : Set (ℤ × ℕ)))
    (hm : ∀ c ∈ C, 5 ≤ c.2) (h5 : 5 ∈ C.image Prod.snd) (hp : ∀ c ∈ C, c.2 ∣ 1260) :
    ¬Int.IsCoveringSystem C := by
  intro hc
  have h := lcm_moduli_ge_1440_of_distinct_covering_min_five C hc hd hm
    (Finset.mem_image.mp h5)
  have hle := Nat.le_of_dvd (by decide : 0 < 1260) (Finset.lcm_dvd (f := Prod.snd) hp)
  omega

-- The packed count includes the last point even at the largest admissible digit sum.
example : MinimumFive.best 2046 (TrifonovCovering.periodicMask 11 2046) 1 1 = 2046 := by
  decide +kernel

-- A class modulo one already covers the period. Neither symmetry pruning nor the cardinality
-- test may reject this assignment.
example : MinimumFive.reject 5 [] [(1, [(1, 4)])] [] (TrifonovCovering.periodicMask 11 5) =
    false := by decide +kernel

end MathlibExtTest.CoveringSystem.MinFive
