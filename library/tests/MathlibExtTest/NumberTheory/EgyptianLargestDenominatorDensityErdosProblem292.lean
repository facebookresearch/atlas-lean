/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLargestDenominatorDensityErdosProblem292

/-!
# Tests for largest denominators of Egyptian fractions for one

`1 = 1/1` and `1 = 1/2 + 1/3 + 1/6` make `1` and `6` largest unit denominators, while no
subset of `{1, 2}` containing `2` has reciprocal sum `1`, so `2` is not one. The density
statement is used in its unfolded form.
-/

namespace MathlibExtTest.NumberTheory.EgyptianLargestDenominatorDensityErdosProblem292

open Filter Topology MathlibExt.NumberTheory.EgyptianLargestDenominatorDensityErdosProblem292Wanted

example : IsLargestUnitDenominator 1 := ⟨{1}, by decide, by decide, by norm_num⟩

example : IsLargestUnitDenominator 6 :=
  ⟨{2, 3, 6}, by decide, by decide, by norm_num [Finset.sum_insert]⟩

example : ¬ IsLargestUnitDenominator 2 := by
  rintro ⟨S, hS, h2, hsum⟩
  have hS' : S ⊆ {1, 2} := by
    intro x hx
    have := Finset.mem_Icc.mp (hS hx)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  by_cases h1 : 1 ∈ S
  · have : S = {1, 2} := Finset.Subset.antisymm hS' (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    subst this
    norm_num at hsum
  · have : S = {2} := Finset.Subset.antisymm (by
      intro x hx
      have := hS' hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl
      · exact absurd hx h1
      · rfl) (Finset.singleton_subset_iff.mpr h2)
    subst this
    norm_num at hsum

example : Tendsto (fun N : ℕ => (({n | IsLargestUnitDenominator n} ∩ Set.Icc 1 N).ncard : ℝ) / N)
    atTop (𝓝 1) :=
  largestUnitDenominatorsDensityOne_holds

end MathlibExtTest.NumberTheory.EgyptianLargestDenominatorDensityErdosProblem292
