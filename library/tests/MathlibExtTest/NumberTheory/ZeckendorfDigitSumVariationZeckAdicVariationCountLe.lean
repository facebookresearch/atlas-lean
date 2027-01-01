/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationCountLe

open MeasureTheory MetaMathlibExt

namespace MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationCountLe

private lemma zeckendorf_two : Nat.zeckendorf 2 = [3] :=
  Nat.zeckendorf_sum_fib (l := [3]) (by simp [List.IsZeckendorfRep])

private lemma zeckendorf_four : Nat.zeckendorf 4 = [4, 2] :=
  Nat.zeckendorf_sum_fib (l := [4, 2]) (by unfold List.IsZeckendorfRep; decide)

-- For the shift `r = 2` at `n = 2`: `s(4) - s(2) = 2 - 1 = 1`.
private lemma variation_two :
    ((Nat.zeckendorf (2 + 2)).length : ℤ) - (Nat.zeckendorf 2).length = 1 := by
  rw [zeckendorf_two, show 2 + 2 = 4 from rfl, zeckendorf_four]
  rfl

-- The truncated variation of order `3` differs from the variation:
-- `Δ_3^{(2)}(i(2)) = s_3(i(4)) - s_3(i(2)) = 1 - 1 = 0`, since `4 = F_4 + F_2` and `2 = F_3`.
private lemma truncVariation_two : zeckAdicTruncVariation 2 3 (zeckAdicOfNat 2) = 0 := by
  rw [zeckAdicTruncVariation, zeckOdometer_iterate_zeckAdicOfNat]
  simp only [zeckAdicOfNat, zeckendorf_two, show 2 + 2 = 4 from rfl, zeckendorf_four]
  decide

variable (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
  (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)

include hX hT in
/-- A single `n < N` with `s(n + r) - s(n) = d` and `Δ_k^{(r)}(i(n)) = d'` already gives
`1 / N ≤ r φ³ ℙ(Δ^{(r)} = d, Δ_k^{(r)} = d')` (first part of the lemma). -/
private lemma inv_le_of_mem_joint {r N k n : ℕ} (hr : 1 ≤ r) (hn : n < N)
    {d d' : ℤ} (hd : ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d)
    (hd' : zeckAdicTruncVariation r k (zeckAdicOfNat n) = d') :
    (1 : ℝ) / N ≤ r * Real.goldenRatio ^ 3 *
      (μ {x | zeckAdicVariation r x = d ∧ zeckAdicTruncVariation r k x = d'}).toReal := by
  refine le_trans ?_ (zeckAdicVariation_count_le μ hX hT (N := N) (k := k) hr (by omega) d d').1
  have hc : 1 ≤ ({n ∈ Finset.range N |
      ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d ∧
        zeckAdicTruncVariation r k (zeckAdicOfNat n) = d'}).card :=
    Finset.card_pos.2 ⟨n, Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, hd, hd'⟩⟩
  gcongr
  exact_mod_cast hc

include hX hT in
/-- A single `n < N` with `s(n + r) - s(n) = d` already gives
`1 / N ≤ r φ³ ℙ(Δ^{(r)} = d)` (second part of the lemma). -/
private lemma inv_le_of_mem {r N n : ℕ} (hr : 1 ≤ r) (hn : n < N) {d : ℤ}
    (hd : ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d) :
    (1 : ℝ) / N ≤ r * Real.goldenRatio ^ 3 * (μ {x | zeckAdicVariation r x = d}).toReal := by
  refine le_trans ?_ (zeckAdicVariation_count_le μ hX hT (N := N) (k := 2) hr (by omega) d 0).2
  have hc : 1 ≤ ({n ∈ Finset.range N |
      ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d}).card :=
    Finset.card_pos.2 ⟨n, Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, hd⟩⟩
  gcongr
  exact_mod_cast hc

-- First part with `r = 2`, `N = 3`, `k = 3`, `d = 1`, `d' = 0`: the witness `n = 2` has a
-- variation and a truncated variation that differ.
example : (1 : ℝ) / 3 ≤ 2 * Real.goldenRatio ^ 3 *
    (μ {x | zeckAdicVariation 2 x = 1 ∧ zeckAdicTruncVariation 2 3 x = 0}).toReal := by
  exact_mod_cast inv_le_of_mem_joint μ hX hT (r := 2) (N := 3) (by norm_num)
    (by norm_num) variation_two truncVariation_two

-- Second part with `r = 2`, `N = 3`, `d = 1`.
example : (1 : ℝ) / 3 ≤ 2 * Real.goldenRatio ^ 3 *
    (μ {x | zeckAdicVariation 2 x = 1}).toReal := by
  exact_mod_cast inv_le_of_mem μ hX hT (r := 2) (N := 3) (by norm_num) (by norm_num)
    variation_two

-- Corollary: the value `1` of `Δ^{(2)}` together with `Δ_3^{(2)} = 0` has positive measure.
example : 0 < μ {x | zeckAdicVariation 2 x = 1 ∧ zeckAdicTruncVariation 2 3 x = 0} := by
  have h := inv_le_of_mem_joint μ hX hT (r := 2) (N := 3) (by norm_num)
    (by norm_num) variation_two truncVariation_two
  have hpos : 0 < (μ {x | zeckAdicVariation 2 x = 1 ∧
      zeckAdicTruncVariation 2 3 x = 0}).toReal := by
    by_contra hc
    have h0 : (μ {x | zeckAdicVariation 2 x = 1 ∧
        zeckAdicTruncVariation 2 3 x = 0}).toReal = 0 := le_antisymm (not_lt.1 hc)
      ENNReal.toReal_nonneg
    rw [h0, mul_zero] at h
    norm_num at h
  exact (ENNReal.toReal_pos_iff.1 hpos).1

-- The fibres `{Δ^{(r)} = d}` of the variation are measurable sets.
example (r : ℕ) (d : ℤ) : MeasurableSet {x : ℕ → Bool | zeckAdicVariation r x = d} :=
  measurable_zeckAdicVariation r (measurableSet_singleton d)

-- The absolute value of the variation is measurable.
example (r : ℕ) : Measurable fun x => (zeckAdicVariation r x).natAbs :=
  (measurable_of_countable Int.natAbs).comp (measurable_zeckAdicVariation r)

end MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationCountLe
