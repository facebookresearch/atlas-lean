/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Interval
public import MathlibExt.MeasureTheory.ScottishBook163.Stages

/-!
# Repricing a mark after restricting its coordinates

A level-`k` thin mark restricted to a nonempty index set `J = I ∩ (m,n]` remains thin at that
level, with carrier the rank-`n` hull of the rank-`m` prefix pullback. A base mark restricts
to any nonempty subset `J` of its indices `I`, with a carrier containing the original one.
In both cases the new weight is the old weight times `(|I| / |J|) ^ exponent k`, where `k`
is the level determining the original price.

## References

* [M. Talagrand, *Maharam's problem* (§3, Lemma 3.1; §5, Lemma 5.2)][talagrand2006maharam]
-/

@[expose] public section

open scoped NNReal ENNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- A change of denominator from `s` to `r` multiplies the price by `(s / r) ^ exponent k`. -/
theorem price_restrict (k N s r : ℕ) (hs : s ≠ 0) :
    price k N r = price k N s * ((s : ℝ≥0) / r) ^ exponent k := by
  rw [price, price, mul_assoc, ← NNReal.mul_rpow]
  congr 2
  exact (div_mul_div_cancel₀ (by exact_mod_cast hs : (s : ℝ≥0) ≠ 0)).symm

/-- A thin mark remains in the same class after intersection with an interval of indices,
provided at least one index remains. Its carrier changes by pulling back and taking the hull. -/
theorem restrict_thin_mark {k : ℕ} {ν : Event → ℝ≥0∞} {x : Mark Event}
    (hx : x ∈ thinFamily k ν) (m n : ℕ) (z : Point)
    (hJ : (x.indices.filter (fun i ↦ m < i ∧ i ≤ n)).Nonempty) :
    let J := x.indices.filter (fun i ↦ m < i ∧ i ≤ n)
    (⟨hull n (pinPreimage m z x.carrier), J,
      x.weight * ((x.indices.card : ℝ≥0) / J.card) ^ exponent k⟩ : Mark Event) ∈
      thinFamily k ν := by
  obtain ⟨hne, hzero, hcard, hw, hthin⟩ := hx
  let J := x.indices.filter (fun i ↦ m < i ∧ i ≤ n)
  have hsub : J ⊆ x.indices := Finset.filter_subset _ _
  refine ⟨hJ, fun h ↦ hzero (hsub h), (Finset.card_le_card hsub).trans hcard, ?_,
    hthin.restrict_interval m n z⟩
  exact hw ▸ (price_restrict k (thinBudget k) _ J.card (Finset.card_ne_zero.mpr hne)).symm

/-- Removing coordinates from a base mark enlarges the carrier and changes the weight by
exactly the same ratio. -/
theorem restrict_base_mark {x : Mark Event} (hx : x ∈ baseFamily) {J : Finset ℕ}
    (hJ : J ⊆ x.indices) (hne : J.Nonempty) :
    ∃ (k : ℕ) (z : Point), 0 < k ∧ x.carrier ≤ avoid J z ∧
      (⟨avoid J z, J, x.weight * ((x.indices.card : ℝ≥0) / J.card) ^ exponent k⟩ : Mark Event) ∈
        baseFamily := by
  obtain ⟨k, hk, hpos, h0, hc, hw, z, hz⟩ := hx
  refine ⟨k, z, hk, ?_, k, hk, hne, fun h ↦ h0 (hJ h),
    (Finset.card_le_card hJ).trans hc, ?_, z, rfl⟩
  · rw [hz]
    intro y hy
    exact mem_avoid.mpr fun n hn ↦ mem_avoid.mp hy n (hJ hn)
  · exact hw ▸ (price_restrict k (baseBudget k) _ J.card (Finset.card_ne_zero.mpr hpos)).symm

end MathlibExt.MeasureTheory.Talagrand
