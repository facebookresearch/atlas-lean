/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import Mathlib.Tactic.NormNum

/-!
# Tests of the signed excedance sum with separated first points

Concrete integer instances cover no distinguished points, one distinguished point, and
several distinguished points, including both the least permitted positive size and larger sizes.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Corollary 49.
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc

open MetaMathlibExt

example : ¬ FirstPointsInDistinctCycles 2 4 (Equiv.swap 0 1) := by
  decide

example :
    ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles 0 2),
      (3 : ℤ) ^ excedanceCount 2 σ * (-1) ^ cycleQuotientCount σ = -2 := by
  have h := firstPoints_excedance_cycle_sum_neg_succ (3 : ℤ) 2 0 (by decide)
  norm_num at h
  exact h

example :
    ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles 1 3),
      (2 : ℤ) ^ excedanceCount 3 σ * (-2) ^ cycleQuotientCount σ = 4 := by
  have h := firstPoints_excedance_cycle_sum_neg_succ (2 : ℤ) 2 1 (by decide)
  norm_num at h
  exact h

example :
    ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles 2 3),
      (2 : ℤ) ^ excedanceCount 3 σ * (-3) ^ cycleQuotientCount σ = 9 := by
  have h := firstPoints_excedance_cycle_sum_neg_succ (2 : ℤ) 1 2 (by decide)
  norm_num at h
  exact h

example :
    ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles 2 4),
      (2 : ℤ) ^ excedanceCount 4 σ * (-3) ^ cycleQuotientCount σ = -9 := by
  have h := firstPoints_excedance_cycle_sum_neg_succ (2 : ℤ) 2 2 (by decide)
  norm_num at h
  exact h

example :
    ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles 2 5),
      (3 : ℤ) ^ excedanceCount 5 σ * (-3) ^ cycleQuotientCount σ = -108 := by
  have h := firstPoints_excedance_cycle_sum_neg_succ (3 : ℤ) 3 2 (by decide)
  norm_num at h
  exact h

end AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc

end MathlibExtTest.Combinatorics.Enumerative
