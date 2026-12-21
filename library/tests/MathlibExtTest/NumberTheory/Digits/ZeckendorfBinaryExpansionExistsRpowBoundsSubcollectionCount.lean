/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsRpowBoundsSubcollectionCount

/-! # Tests for the power-law bounds for the subcollection count -/

open Filter MetaMathlibExt
open scoped Topology

example (L L' : List ℕ) (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hL' : 2 ≤ L'.length) (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L')
    {H' : ℕ → ℕ} (hmono : StrictMono H') (hpos : ∀ k, 0 < H' k)
    (hbij : Set.BijOn (zeckendorfEval H') (periodicZeckendorfCollection L') Set.univ) :
    let z : ℝ → ℝ := fun x => subcollectionCount (periodicZeckendorfCollection L) H' x
    Tendsto z atTop atTop ∧ Tendsto (fun x => z x / x) atTop (𝓝 0) := by
  let z : ℝ → ℝ := fun x => subcollectionCount (periodicZeckendorfCollection L) H' x
  change Tendsto z atTop atTop ∧ Tendsto (fun x => z x / x) atTop (𝓝 0)
  obtain ⟨γ, a, b, hγ, hγ', ha, hb, h⟩ :=
    exists_rpow_bounds_subcollectionCount L L' hL he hL' he' hsub hmono hpos hbij
  have hx : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  constructor
  · refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop hγ).const_mul_atTop ha)
    filter_upwards [h, hx] with x hx' hxp
    exact ((lt_div_iff₀ (Real.rpow_pos_of_pos hxp γ)).mp hx'.1).le
  · have hlim : Tendsto (fun x : ℝ => b * x ^ (γ - 1)) atTop (𝓝 0) := by
      simpa only [neg_sub, mul_zero] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr hγ')).const_mul b
    have hmajor : ∀ᶠ x : ℝ in atTop, z x / x ≤ |b| * x ^ (γ - 1) := by
      rw [abs_of_pos hb]
      filter_upwards [h, hx] with x hx' hxp
      rw [Real.rpow_sub hxp, Real.rpow_one, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hxp.le
      exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hxp γ)).mp hx'.2).le
    rw [abs_of_pos hb] at hmajor
    exact squeeze_zero' (hx.mono fun x hxp => div_nonneg (by positivity) hxp.le) hmajor hlim
