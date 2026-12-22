/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# The nearest sum-zero family

For `f : Fin K → E` in a normed space over `𝕜` (`ℝ` or `ℂ`) with `K > 0`, the minimum of
`∑ i, ‖f i - g i‖ ^ 2` over families `g` with `∑ i, g i = 0` is `‖∑ i, f i‖ ^ 2 / K`, attained by
subtracting the mean: `g i = f i - K⁻¹ • ∑ j, f j`.

The lower bound is the triangle inequality and the Cauchy–Schwarz inequality for real sums.

## Main results

* `isLeast_sum_norm_sub_sq_of_sum_eq_zero`: the minimum and its attainment.
-/

@[expose] public section

open Finset

/-- In a real or complex normed space, for `f : Fin K → E` with `K > 0`,
`K⁻¹ * ‖∑ i, f i‖ ^ 2` is the least value of `∑ i, ‖f i - g i‖ ^ 2` over `g` with
`∑ i, g i = 0`, attained at `g i = f i - K⁻¹ • ∑ j, f j`. -/
theorem isLeast_sum_norm_sub_sq_of_sum_eq_zero {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (K : ℕ) (hK : 0 < K) (f : Fin K → E) :
    IsLeast
      {r : ℝ | ∃ g : Fin K → E, (∑ i : Fin K, g i = 0) ∧ r = ∑ i : Fin K, ‖f i - g i‖ ^ 2}
      ((K : ℝ)⁻¹ * ‖∑ i : Fin K, f i‖ ^ 2) ∧
    (let g : Fin K → E := fun i => f i - ((K : 𝕜)⁻¹ • ∑ j : Fin K, f j)
     ∑ i : Fin K, g i = 0 ∧ ∑ i : Fin K, ‖f i - g i‖ ^ 2 = (K : ℝ)⁻¹ * ‖∑ i : Fin K, f i‖ ^ 2) := by
  set m := (K : 𝕜)⁻¹ • ∑ j : Fin K, f j
  set g₀ : Fin K → E := fun i => f i - m
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKr
  have hK𝕜 : (K : 𝕜) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp hK
  have hg0_bal : ∑ i : Fin K, g₀ i = 0 := by
    simp only [g₀, Finset.sum_sub_distrib]
    rw [Finset.sum_const, Finset.card_fin]
    rw [show K • m = ∑ j : Fin K, f j from by
      simp only [m]
      rw [← Nat.cast_smul_eq_nsmul 𝕜]
      rw [smul_inv_smul₀ hK𝕜]]
    exact sub_self _
  have hfg0 : ∀ i : Fin K, f i - g₀ i = m := by
    intro i; simp [g₀]
  have hsum_eq : ∑ i : Fin K, ‖f i - g₀ i‖ ^ 2 = (K : ℝ)⁻¹ * ‖∑ i : Fin K, f i‖ ^ 2 := by
    simp_rw [hfg0]
    rw [Finset.sum_const, Finset.card_fin]
    simp only [m, norm_smul, norm_inv, RCLike.norm_natCast]
    rw [nsmul_eq_mul]
    have hKne' : (K : ℝ) ≠ 0 := ne_of_gt hKr
    rw [mul_pow]
    rw [show (K : ℝ) * ((↑K)⁻¹ ^ 2 * ‖∑ j : Fin K, f j‖ ^ 2) =
        (↑K * (↑K)⁻¹ ^ 2) * ‖∑ j : Fin K, f j‖ ^ 2 from by ring]
    congr 1
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hKne', one_mul]
  have hlb : ∀ r ∈ {r : ℝ | ∃ g : Fin K → E, (∑ i : Fin K, g i = 0) ∧
      r = ∑ i : Fin K, ‖f i - g i‖ ^ 2},
      (K : ℝ)⁻¹ * ‖∑ i : Fin K, f i‖ ^ 2 ≤ r := by
    intro r hr
    obtain ⟨g, hgbal, hrg⟩ := hr
    rw [hrg]
    rw [inv_mul_le_iff₀ hKr]
    have hsub : ∑ i : Fin K, (f i - g i) = ∑ i : Fin K, f i := by
      simp [Finset.sum_sub_distrib, hgbal]
    calc ‖∑ i : Fin K, f i‖ ^ 2
        = ‖∑ i : Fin K, (f i - g i)‖ ^ 2 := by rw [hsub]
      _ ≤ (∑ i : Fin K, ‖f i - g i‖) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (↑K) * ∑ i : Fin K, ‖f i - g i‖ ^ 2 := by
          have hcs := sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun i : Fin K => ‖f i - g i‖) (fun _ => (1 : ℝ))
          simp [one_pow, Finset.sum_const] at hcs
          linarith
  constructor
  · exact ⟨⟨g₀, hg0_bal, hsum_eq.symm⟩, hlb⟩
  · exact ⟨hg0_bal, hsum_eq⟩
