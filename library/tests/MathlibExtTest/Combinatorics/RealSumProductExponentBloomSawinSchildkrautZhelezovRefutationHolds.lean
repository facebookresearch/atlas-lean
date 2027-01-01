/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RealSumProductExponentBloomSawinSchildkrautZhelezovRefutationHolds

/-!
# Tests for the Bloom–Sawin–Schildkraut–Zhelezov bound

These tests combine `sumProductExponent < 2` with the other proved bounds on the real sum-product
exponent and deduce existential statements about arbitrarily large finite sets of reals achieving a
uniform positive exponent saving `c > 0`.
-/

namespace MathlibExtTest.Combinatorics.RealSumProductExponentBloomSawinSchildkrautZhelezovRefutationHolds

open MathlibExt.Combinatorics.RealSumProductExponentWanted Filter
open scoped Pointwise

/-- The historical Erdős–Szemerédi value `2` of the real sum-product exponent is wrong. -/
example : ¬ erdosSzemerediHistoricalConjecture :=
  bloomSawinSchildkrautZhelezovRefutation_holds.ne

/-- Together with the Rudnev–Stevens lower bound, the exponent lies in `[1558/1167, 2)`. -/
example : sumProductExponent ∈ Set.Ico ((1558 : ℝ) / 1167) 2 :=
  ⟨rudnevStevensLowerBound_holds, bloomSawinSchildkrautZhelezovRefutation_holds⟩

/-- The new bound is strictly sharper than the Erdős–Szemerédi upper bound `2`. -/
example : sumProductExponent < 2 ∧ erdosSzemerediHistoricalUpperBound :=
  ⟨bloomSawinSchildkrautZhelezovRefutation_holds, erdosSzemerediHistoricalUpperBound_holds⟩

/-- There exists a fixed positive saving `c > 0` such that arbitrarily large finite real sets `A`
satisfy `max (|A + A|, |A * A|) ≤ |A| ^ (2 - c)`. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ A : Finset ℝ, N ≤ A.card ∧
    (sumProductMaxCard A : ℝ) ≤ (A.card : ℝ) ^ (2 - c) := by
  have hlt : sumProductExponent < 2 := bloomSawinSchildkrautZhelezovRefutation_holds
  set c : ℝ := (2 - sumProductExponent) / 2 with hc_def
  have hc : 0 < c := by rw [hc_def]; linarith
  have hlt' : sumProductExponent < 2 - c := by rw [hc_def]; linarith
  have hfreq : ∃ᶠ n in atTop, sumProductLevelMinimum n < 2 - c :=
    frequently_lt_of_liminf_lt sumProductLevelMinimum_isBoundedUnder_le.isCoboundedUnder_ge hlt'
  refine ⟨c, hc, fun N => ?_⟩
  obtain ⟨n, hn, hmin⟩ := frequently_atTop.mp hfreq (max N 2)
  obtain ⟨⟨A, hA, hval⟩, -⟩ := sumProductLevelMinimum_isLeast n
  have hA2 : 2 ≤ A.card := by rw [hA]; exact le_of_max_le_right hn
  refine ⟨A, by rw [hA]; exact le_of_max_le_left hn, ?_⟩
  have hr : sumProductRatio A < 2 - c := by rw [← hval]; exact hmin
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
  have hlog : 0 < Real.log (A.card : ℝ) := Real.log_pos (by exact_mod_cast hA2)
  rw [sumProductRatio_eq, div_lt_iff₀ hlog] at hr
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hpos : (0 : ℝ) < sumProductMaxCard A := by
    rw [sumProductMaxCard_eq]
    have h1 : A.card ≤ (A + A).card := Finset.card_le_card_add_left hne
    have h2 : 0 < max (A + A).card (A * A).card :=
      lt_of_lt_of_le (by omega) (h1.trans (le_max_left _ _))
    exact_mod_cast h2
  rw [Real.rpow_def_of_pos hApos, ← Real.log_le_iff_le_exp hpos]
  linarith

end MathlibExtTest.Combinatorics.RealSumProductExponentBloomSawinSchildkrautZhelezovRefutationHolds
