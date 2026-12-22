/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsRepresentationMallowsRepAeMatchingFractionOne

/-!
# Matching fractions at specific lags

We specialize the limit at zero lag and deduce a simultaneous frequency bound at two
positive lags after discarding the countable set of rationals.
-/

open MetaMathlibExt MeasureTheory Filter

namespace MathlibExtTest.NumberTheory.MallowsRepresentationMallowsRepAeMatchingFractionOne

example :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), Irrational x →
      Tendsto (fun n : ℕ => (((Finset.range n).filter fun i =>
        mallowsRep x i = mallowsRep x i).card : ℝ) / n) atTop (nhds 1) := by
  filter_upwards [mallowsRep_ae_matchingFraction_one] with x hx
  exact fun hi => hx hi 0

example :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ᶠ n : ℕ in atTop,
      n < 2 * ((Finset.range n).filter fun i => mallowsRep x i = mallowsRep x (i + 1)).card ∧
      n < 2 * ((Finset.range n).filter fun i => mallowsRep x i = mallowsRep x (i + 5)).card := by
  have hi : ∀ᵐ x : ℝ, Irrational x := (Set.countable_range ((↑) : ℚ → ℝ)).ae_notMem volume
  filter_upwards [mallowsRep_ae_matchingFraction_one, ae_restrict_of_ae hi] with x hx hirr
  have half (ℓ : ℕ) : ∀ᶠ n : ℕ in atTop,
      n < 2 * ((Finset.range n).filter fun i => mallowsRep x i = mallowsRep x (i + ℓ)).card := by
    have h := (tendsto_order.mp (hx hirr ℓ)).1 (1 / 2) (by norm_num)
    filter_upwards [h, eventually_gt_atTop 0] with n hn hp
    rw [div_lt_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm] at hn
    exact_mod_cast hn
  exact (half 1).and (half 5)

end MathlibExtTest.NumberTheory.MallowsRepresentationMallowsRepAeMatchingFractionOne
