/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiRepresentations

/-!
# Tests for base phi expansions
-/

open scoped goldenRatio

namespace MetaMathlibExt

-- The two initial counts use different Bergman words: 1 and 10.01.
example : naturalExpansionCount 1 = 1 ∧ naturalExpansionCount 2 = 2 :=
  naturalExpansionCount_fib 0

-- Both families have acquired copies of the repeating block at this index.
example : naturalExpansionCount 8 = 5 ∧ naturalExpansionCount 13 = 13 :=
  naturalExpansionCount_fib 2

-- The leftmost digit of 10.01 can be flipped to give a second natural expansion of 2.
example : ({0, -1, -2} : Finset ℤ) ∈ naturalExpansions 2 :=
  (mem_naturalExpansions_iff_of_bergman (N := 2) isBergmanExpansion_one_neg_two
    (by norm_num [basePhiValue_one_neg_two])).2
      ⟨zero_neg_one_neg_two_mem_knottExpansions, by decide⟩

-- The expansion .11 ends at position -2, unlike the Bergman expansion 1.
example : ({-1, -2} : Finset ℤ) ∉ naturalExpansions 1 := by
  have hB : IsBergmanExpansion ({0} : Finset ℤ) := isBergmanExpansion_iff.2 (by simp)
  have hv : basePhiValue {0} = (1 : ℝ) := by simp [basePhiValue_eq_sum]
  intro h
  exact (by decide : ({-1, -2} : Finset ℤ).min ≠ ({0} : Finset ℤ).min)
    ((mem_naturalExpansions_iff_of_bergman (N := 1) hB (by simpa using hv)).1 h).2

-- Zero has no occupied positions and needs no flips.
example : Relation.ReflTransGen IsGoldenMeanFlip ∅ ∅ :=
  reflTransGen_isGoldenMeanFlip_of_isBergmanExpansion 0
    (by simp [isBergmanExpansion_iff]) (by norm_num [basePhiValue_empty])
    (by norm_num [basePhiValue_empty])

-- The three adjacent occupied positions in 1.11 require choosing the highest pair to carry.
example : Relation.ReflTransGen IsGoldenMeanFlip {1, -2} {0, -1, -2} :=
  reflTransGen_isGoldenMeanFlip_of_isBergmanExpansion 2 isBergmanExpansion_one_neg_two
    (by norm_num [basePhiValue_one_neg_two]) (by norm_num [basePhiValue_zero_neg_one_neg_two])

-- This expansion of 2 has two more occupied positions than the Bergman expansion.
example : Relation.ReflTransGen IsGoldenMeanFlip {1, -2} {0, -1, -3, -4} := by
  apply reflTransGen_isGoldenMeanFlip_of_isBergmanExpansion 2 isBergmanExpansion_one_neg_two
    (by norm_num [basePhiValue_one_neg_two])
  have hcarry : φ ^ (-3 : ℤ) + φ ^ (-4 : ℤ) = φ ^ (-2 : ℤ) := calc
    _ = φ ^ (-4 : ℤ) * (φ + 1) := by
      rw [show (-3 : ℤ) = -4 + 1 by decide, zpow_add_one₀ Real.goldenRatio_ne_zero]
      ring
    _ = φ ^ (-4 : ℤ) * φ ^ (2 : ℤ) := by rw [zpow_ofNat, Real.goldenRatio_sq]
    _ = _ := by rw [show (-2 : ℤ) = -4 + 2 by decide, zpow_add₀ Real.goldenRatio_ne_zero]
  change basePhiValue {0, -1, -3, -4} = (2 : ℝ)
  rw [← basePhiValue_zero_neg_one_neg_two]
  rw [basePhiValue_eq_sum, basePhiValue_eq_sum, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), hcarry]

-- The expansion 10.01 has value 2: its leading digit contributes at most 2, and its value
-- is strictly below the contribution of a digit at the next position.
example : φ ^ (1 : ℤ) ≤ (2 : ℝ) ∧ (2 : ℝ) < φ ^ (2 : ℤ) := by
  rw [← basePhiValue_one_neg_two]
  refine ⟨BasePhiRepresentations.value_pow_le_of_mem (by decide), ?_⟩
  apply BasePhiRepresentations.bergman_value_lt isBergmanExpansion_one_neg_two
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  omega

-- Any Bergman expansion of 2 has exactly the two occupied positions of 10.01.
example {S : Finset ℤ} (hS : IsBergmanExpansion S) (hval : basePhiValue S = 2) :
    S = {1, -2} :=
  BasePhiRepresentations.bergman_eq_of_value_eq hS isBergmanExpansion_one_neg_two
    (hval.trans basePhiValue_one_neg_two.symm)

-- The contribution of the two fractional digits in .11 is exactly one.
example : φ ^ (-1 : ℤ) + φ ^ (-2 : ℤ) = 1 := by
  simpa only [show (-1 : ℤ) - 1 = -2 by decide, neg_add_cancel, zpow_zero]
    using BasePhiRepresentations.pow_add_prev (-1)

-- The Bergman words for 2 and 3 have respectively two and three zeros in the first gap.
-- For 8, the two gaps both have three zeros, so the second step subtracts the initial count.
-- These checks use the independent Fibonacci counting theorem, not the gap recurrence.
example : naturalExpansionCount 2 = 2 ∧ naturalExpansionCount 3 = 2 ∧
    naturalExpansionCount 8 = 5 :=
  ⟨(naturalExpansionCount_fib 0).2, (naturalExpansionCount_fib 1).1,
    (naturalExpansionCount_fib 2).1⟩

-- Client: 100.01 represents 3; its odd gap has three zeros and gives r₁ = 2.
example : (naturalExpansionCount 3 : ℤ) = 2 := by
  let p (k : ℕ) : ℤ := if k = 0 then -2 else 2
  let r (k : ℕ) : ℤ := if k = 0 then 1 else 2
  have hpos : (Finset.range (1 + 1)).image p = {2, -2} := by decide
  have hφ : φ + φ ^ (-2 : ℤ) = (2 : ℝ) := by
    simpa only [basePhiValue_eq_sum, Finset.sum_pair (by decide : (1 : ℤ) ≠ -2), zpow_one]
      using basePhiValue_one_neg_two
  have hval : basePhiValue ((Finset.range (1 + 1)).image p) = (3 : ℝ) := by
    rw [hpos, basePhiValue_eq_sum, Finset.sum_pair (by decide), zpow_ofNat, Real.goldenRatio_sq]
    linarith only [hφ]
  change (naturalExpansionCount 3 : ℤ) = r 1
  refine naturalExpansionCount_eq_of_recursion 3 1 p ?_ hval (fun _ => 3) ?_ r ?_ ?_ ?_
  · intro k hk
    have : k = 0 := by omega
    subst k
    decide
  · intro k hk1 hk2
    have : k = 1 := by omega
    subst k
    decide
  · rfl
  · intro _
    constructor
    · rintro ⟨a, ha⟩
      omega
    · intro _
      decide
  · intro k hk1 hk2
    omega

-- A window of length one at position `R` holds exactly one support of value `φ ^ R`, namely `{R}`:
-- the empty window holds no support of value `φ ^ R` and one support of value `0`.
open BasePhiRepresentations in
example (R : ℤ) : (slice R 1 (φ ^ R)).card = 1 := by
  rw [card_slice_succ]
  simp [slice, basePhiValue_empty, Finset.filter_singleton]
  exact (zpow_ne_zero R Real.goldenRatio_ne_zero).symm

-- The least position of `{2, 5, 3}` is `2`.
example : ({2, 5, 3} : Finset ℤ).min = (2 : WithTop ℤ) :=
  BasePhiRepresentations.min_eq_of_mem_of_le (by simp) (by decide)

-- Widening a window by one position never loses supports.
open BasePhiRepresentations in
example (R : ℤ) (n : ℕ) (x : ℝ) : (slice R n x).card ≤ (slice R (n + 1) x).card := by
  rw [card_slice_succ]
  omega

end MetaMathlibExt
