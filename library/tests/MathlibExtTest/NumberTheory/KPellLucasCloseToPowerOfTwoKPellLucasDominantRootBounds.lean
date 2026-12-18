/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.KPellLucasCloseToPowerOfTwoKPellLucasDominantRootBounds

/-!
# Tests for the dominant-root bounds of the `k`-Pell–Lucas polynomial

We exercise `MetaMathlibExt.kPellLucas_dominantRoot_bounds` on concrete instances: at order
two the dominant root is `1 + √2` with `g` equal to `√2 / 4` and the other root `1 - √2`, and
at order three a root exists in `[2, 3]` by continuity.

## References

* Mohamadou Bachabi, Bakary Kourouma, and Alain Togbé, *On k-Pell-Lucas Numbers Close to a
  Power of 2*, INTEGERS 25 (2025), Article A67, Lemma 1.
-/

namespace MathlibExtTest.NumberTheory.KPellLucasCloseToPowerOfTwoKPellLucasDominantRootBounds

open Real

private theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem root_two_eq : (1 + Real.sqrt 2) ^ 2 = 2 * (1 + Real.sqrt 2) + 1 := by
  linear_combination sqrt_two_sq

private theorem root_two_neg_eq : (1 - Real.sqrt 2) ^ 2 = 2 * (1 - Real.sqrt 2) + 1 := by
  linear_combination sqrt_two_sq

private theorem pos_two : (0 : ℝ) < 1 + Real.sqrt 2 := by
  have h := Real.sqrt_nonneg 2
  linarith [h]

private theorem hroot2 : (1 + Real.sqrt 2) ^ 2
    = 2 * (1 + Real.sqrt 2) ^ (2 - 1)
      + ∑ i ∈ Finset.range (2 - 1), (1 + Real.sqrt 2) ^ i := by
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Finset.sum_range_one, pow_zero]
  exact root_two_eq

-- At order two the dominant root is `1 + √2`, and `g` there equals `√2 / 4`.
example : (0.276 : ℝ) < Real.sqrt 2 / 4 ∧ Real.sqrt 2 / 4 < 0.5 := by
  obtain ⟨⟨hglo, hghi, -⟩, -, -⟩ :=
    MetaMathlibExt.kPellLucas_dominantRoot_bounds 2 le_rfl (1 + Real.sqrt 2) pos_two hroot2
  have hD2 : (((2 : ℕ) : ℝ) + 1) * (1 + Real.sqrt 2) ^ 2
      - 3 * (((2 : ℕ)) : ℝ) * (1 + Real.sqrt 2) + (((2 : ℕ)) : ℝ) - 1 = 4 := by
    norm_num
    linear_combination 3 * root_two_eq
  have eα : (1 + Real.sqrt 2) - 1 = Real.sqrt 2 := by ring
  rw [hD2, eα] at hglo hghi
  exact ⟨hglo, hghi⟩

-- The other root `1 - √2` also has denominator `4`.
example : ‖((((1 - Real.sqrt 2 : ℝ)) : ℂ) - 1) / 4‖ < 1 := by
  have hβ2 : ((1 - Real.sqrt 2 : ℝ) : ℂ) ^ 2
      = 2 * ((1 - Real.sqrt 2 : ℝ) : ℂ) ^ (2 - 1)
        + ∑ i ∈ Finset.range (2 - 1), ((1 - Real.sqrt 2 : ℝ) : ℂ) ^ i := by
    simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Finset.sum_range_one, pow_zero]
    exact_mod_cast root_two_neg_eq
  have hne : ((1 - Real.sqrt 2 : ℝ) : ℂ) ≠ ((1 + Real.sqrt 2 : ℝ) : ℂ) := by
    intro h
    rw [Complex.ofReal_inj] at h
    have h0 : Real.sqrt 2 = 0 := by linarith [h]
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact hpos.ne' h0
  obtain ⟨⟨-, -, hcx⟩, -, -⟩ :=
    MetaMathlibExt.kPellLucas_dominantRoot_bounds 2 le_rfl (1 + Real.sqrt 2) pos_two hroot2
  have h := hcx ((1 - Real.sqrt 2 : ℝ) : ℂ) hβ2 hne
  have hβ2clean : ((1 - Real.sqrt 2 : ℝ) : ℂ) ^ 2
      = 2 * ((1 - Real.sqrt 2 : ℝ) : ℂ) + 1 := by
    exact_mod_cast root_two_neg_eq
  have hD : ((((2 : ℕ)) : ℂ) + 1) * ((1 - Real.sqrt 2 : ℝ) : ℂ) ^ 2
      - 3 * (((2 : ℕ)) : ℂ) * ((1 - Real.sqrt 2 : ℝ) : ℂ) + (((2 : ℕ)) : ℂ) - 1 = 4 := by
    simp only [Nat.cast_ofNat]
    linear_combination 3 * hβ2clean
  rw [hD] at h
  exact h

-- Golden-ratio bounds at order two.
example : goldenRatio ^ 2 * (1 - (goldenRatio ^ 2)⁻¹) < 1 + Real.sqrt 2
    ∧ 1 + Real.sqrt 2 < goldenRatio ^ 2 := by
  obtain ⟨-, hglb, hgub⟩ :=
    MetaMathlibExt.kPellLucas_dominantRoot_bounds 2 le_rfl (1 + Real.sqrt 2) pos_two hroot2
  exact ⟨hglb, hgub⟩

-- The root equation has a solution at order three, by continuity.
private theorem exists_root_order_three : ∃ α : ℝ, 2 ≤ α ∧ α ≤ 3 ∧
    α ^ 3 = 2 * α ^ (3 - 1) + ∑ i ∈ Finset.range (3 - 1), α ^ i := by
  let p (x : ℝ) := x ^ 3 - 2 * x ^ 2 - ∑ i ∈ Finset.range 2, x ^ i
  have hp : Continuous p := by unfold p; fun_prop
  have htwo : p 2 ≤ 0 := by
    dsimp only [p]
    rw [show (2 : ℝ) ^ 3 = 2 * 2 ^ 2 from pow_succ' 2 2, sub_self, zero_sub, neg_nonpos]
    exact Finset.sum_nonneg (fun _ _ => pow_nonneg (by norm_num) _)
  have hthree : 0 ≤ p 3 := by
    dsimp only [p]
    rw [show (3 : ℝ) ^ 3 = 3 * 3 ^ 2 from pow_succ' 3 2]
    have hgeom := geom_sum_mul (3 : ℝ) 2
    have hpow : (1 : ℝ) ≤ 3 ^ 2 := by norm_num
    linarith only [hgeom, hpow]
  obtain ⟨α, hα, hpα⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3)
    hp.continuousOn (show 0 ∈ Set.Icc (p 2) (p 3) from ⟨htwo, hthree⟩)
  have hroot : α ^ 3 = 2 * α ^ (3 - 1) + ∑ i ∈ Finset.range (3 - 1), α ^ i := by
    have e31 : (3 : ℕ) - 1 = 2 := rfl
    rw [e31]
    dsimp only [p] at hpα
    linarith only [hpα]
  exact ⟨α, hα.1, hα.2, hroot⟩

-- Every clause applies at the order-three root.
example : ∃ α : ℝ, 2 ≤ α ∧ α ≤ 3 ∧
    (0.276 : ℝ) < (α - 1) / ((3 + 1) * α ^ 2 - 3 * 3 * α + 3 - 1)
    ∧ (α - 1) / ((3 + 1) * α ^ 2 - 3 * 3 * α + 3 - 1) < 0.5
    ∧ (∀ β : ℂ, β ^ 3 = 2 * β ^ 2 + ∑ i ∈ Finset.range 2, β ^ i → β ≠ α →
        ‖(β - 1) / ((3 + 1) * β ^ 2 - 3 * 3 * β + 3 - 1)‖ < 1)
    ∧ goldenRatio ^ 2 * (1 - (goldenRatio ^ 3)⁻¹) < α ∧ α < goldenRatio ^ 2 := by
  obtain ⟨α, h2, h3, hroot⟩ := exists_root_order_three
  have hα : (0 : ℝ) < α := by linarith [h2]
  obtain ⟨⟨hglo, hghi, hcx⟩, hglb, hgub⟩ :=
    MetaMathlibExt.kPellLucas_dominantRoot_bounds 3 (by norm_num) α hα hroot
  have hglo' : (0.276 : ℝ) < (α - 1) / ((3 + 1) * α ^ 2 - 3 * 3 * α + 3 - 1) := by
    simpa [Nat.cast_ofNat] using hglo
  have hghi' : (α - 1) / ((3 + 1) * α ^ 2 - 3 * 3 * α + 3 - 1) < 0.5 := by
    simpa [Nat.cast_ofNat] using hghi
  have hcx' : ∀ β : ℂ, β ^ 3 = 2 * β ^ 2 + ∑ i ∈ Finset.range 2, β ^ i → β ≠ α →
      ‖(β - 1) / ((3 + 1) * β ^ 2 - 3 * 3 * β + 3 - 1)‖ < 1 := by
    intro β hβ hne
    have e31 : (3 : ℕ) - 1 = 2 := rfl
    have hβ' : β ^ 3 = 2 * β ^ (3 - 1) + ∑ i ∈ Finset.range (3 - 1), β ^ i := by
      rw [e31]
      exact hβ
    have h := hcx β hβ' hne
    simpa [Nat.cast_ofNat] using h
  exact ⟨α, h2, h3, hglo', hghi', hcx', hglb, hgub⟩

end MathlibExtTest.NumberTheory.KPellLucasCloseToPowerOfTwoKPellLucasDominantRootBounds
