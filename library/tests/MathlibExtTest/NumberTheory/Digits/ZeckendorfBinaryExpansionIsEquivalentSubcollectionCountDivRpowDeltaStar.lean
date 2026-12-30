/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfSubcollectionAsymptotics
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionIsZeckendorfCollectionPeriodic
import MathlibExt.NumberTheory.Digits.ZeckendorfRealExpansion

/-!
# Testing the subcollection asymptotic for Fibonacci words in ternary notation

The lists $(1,0)$ and $(2,2)$ give a strict pair: every digit in the first collection fits in a
single proper block of the second, whereas the digit two is forbidden in the first. Construct
both sets of weights and an expansion for every integer without assuming any of the hypotheses.
-/

namespace MathlibExtTest.ZeckendorfSubcollectionAsymptotics

open MetaMathlibExt Filter

private theorem ternary_transition : ∃ (H' : ℕ → ℕ) (Q Q' : ℕ → ℝ) (μ : ℕ → ℕ →₀ ℕ) (a a' : ℝ),
    0 < a ∧ 0 < a' ∧ Q' 0 = 1 / 3 ∧
      (∀ x, μ x ∈ periodicZeckendorfCollection [2, 2] ∧ zeckendorfEval H' (μ x) = x) ∧
      Asymptotics.IsEquivalent atTop
        (fun x : ℕ => (subcollectionCount (periodicZeckendorfCollection [1, 0]) H' x : ℝ) /
          (x : ℝ) ^ Real.logb (1 / 3) (Q 0))
        (fun x : ℕ => zeckendorfDeltaStar [1, 0] [2, 2] Q Q'
            (zeckendorfRealEval Q' (zeckendorfRev ((μ x).support.sup (· + 1)) (μ x))) *
          (a / a' ^ Real.logb (1 / 3) (Q 0))) := by
  have pair : IsPeriodicZeckendorfPair [1, 0] [2, 2] := by
    refine ⟨by decide, by decide, by decide, by decide, fun u hu => ?_, fun h => ?_⟩
    · refine ⟨u.support.toList.map (fun j => (Finsupp.single j (u j), j, j + 1)), ?_, ?_, ?_⟩
      · intro t ht
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
        have hd : u j ≤ 1 := periodicZeckendorfCollection_digit_le_sum hu j
        refine ⟨by simp, by simp, Or.inr ⟨?_, ?_, ?_⟩⟩
        · ext i
          by_cases h : j < i <;> simp [h, periodicTheta_apply]
        · simpa [periodicTheta_apply] using Nat.lt_succ_of_le hd
        · ext i
          simp
      · exact List.pairwise_map.mpr (u.support.nodup_toList.imp fun h => by dsimp only; omega)
      · rw [List.map_map]
        exact u.sum_single.symm.trans (Finset.sum_map_toList _ _).symm
    · have hbad := periodicZeckendorfCollection_digit_le_sum (h (periodicTheta_mem one_pos)) 0
      rw [periodicTheta_apply] at hbad
      exact absurd hbad (by decide)
  have weights (L : List ℕ) (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) :
      ∃ (H : ℕ → ℕ) (Q : ℕ → ℝ) (a : ℝ), StrictMono H ∧ (∀ n, 0 < H n) ∧
        Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ ∧
        IsLStarFundamentalSequence L Q ∧ 0 < a ∧
        Tendsto (fun n => (H n : ℝ) * Q 0 ^ n) atTop (nhds a) := by
    obtain ⟨hE, hθ⟩ := isZeckendorfCollection_periodic L hl he
    obtain ⟨H, ⟨hm, hp, hb⟩, _⟩ := (existsUnique_zeckendorf_fundamentalSequence hE _ hθ).1
    obtain ⟨Q, ⟨hq₁, hq₂, hq₃⟩, _⟩ := (existsUnique_lStar_fundamentalSequence L hl he).1
    have hQ : IsLStarFundamentalSequence L Q := ⟨hq₁, hq₂, hq₃⟩
    obtain ⟨a, ha, ht⟩ := exists_pos_tendsto_mul_zeckendorfWeight hl he hm hp hb hQ
    exact ⟨H, Q, a, hm, hp, hb, hQ, ha, ht⟩
  obtain ⟨H, Q, a, hm, hp, hb, hQ, ha, ht⟩ := weights [1, 0] (by decide) (by decide)
  obtain ⟨H', Q', a', hm', hp', hb', hQ', ha', ht'⟩ := weights [2, 2] (by decide) (by decide)
  choose μ hμ using fun x : ℕ => hb'.surjOn (Set.mem_univ x)
  have hthird := ((existsUnique_lStar_fundamentalSequence [2, 2] (by decide) (by decide)).2
    Q' hQ'.strictAnti hQ'.mem_Ioo hQ'.bijOn).2.2 (1 / 3) (by norm_num) (by
      norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]) 0
  have hq : Q' 0 = 1 / 3 := by simpa using hthird
  refine ⟨H', Q, Q', μ, a, a', ha, ha', hq, hμ, ?_⟩
  simpa only [hq] using isEquivalent_subcollectionCount_div_rpow_deltaStar pair hQ hQ'
    hm hp hb hm' hp' hb' ht ht' hμ

end MathlibExtTest.ZeckendorfSubcollectionAsymptotics
