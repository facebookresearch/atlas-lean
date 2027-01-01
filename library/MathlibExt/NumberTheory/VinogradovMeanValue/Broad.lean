/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Power bounds for finite complex sums

If the largest term does not control the sum with a small loss, a second term has
comparable norm. Their ordered pair then controls the full power of the sum.
-/

open scoped BigOperators
open Finset

namespace VinogradovMeanValue.Broad

/-- For a finite nonempty index type, a natural exponent `P ≥ 2` and `δ > 0`, the `P`th power
of the norm of any complex sum is bounded by `(1 + δ) ^ P` times the sum of the `P`th powers
of the norms, plus a positive constant independent of the summands times the sum over ordered
distinct pairs of the norm powers `2` and `P - 2`. -/
public theorem broad_narrow (ι : Type) [Fintype ι] [Nonempty ι] [DecidableEq ι] (P : ℕ)
    (hP : 2 ≤ P) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ι → ℂ,
      ‖∑ i, z i‖ ^ P ≤ (1 + δ) ^ P * (∑ i, ‖z i‖ ^ P) +
        C * ∑ i, ∑ j ∈ univ.erase i, ‖z i‖ ^ 2 * ‖z j‖ ^ (P - 2) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by positivity
  refine ⟨n ^ P * (n / δ) ^ 2, by positivity, fun z ↦ ?_⟩
  obtain ⟨m, hm, hmax⟩ := univ.exists_max_image (fun i ↦ ‖z i‖) univ_nonempty
  by_cases h : ∀ i ∈ univ.erase m, ‖z i‖ ≤ ‖z m‖ * δ / n
  · have hrest : ∑ i ∈ univ.erase m, ‖z i‖ ≤ ‖z m‖ * δ := by
      refine (sum_le_card_nsmul _ _ _ h).trans ?_
      rw [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
        (by positivity)).trans_eq (mul_div_cancel₀ _ hn.ne')
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      ‖∑ i, z i‖ ^ P ≤ ((1 + δ) * ‖z m‖) ^ P := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) _
        rw [← sum_erase_add _ _ hm, add_mul, one_mul, mul_comm δ, add_comm ‖z m‖]
        exact add_le_add_left hrest _
      _ ≤ _ := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact single_le_sum (f := fun i ↦ ‖z i‖ ^ P) (fun _ _ ↦ by positivity) hm
  · push Not at h
    obtain ⟨i, hi, hlarge⟩ := h
    have hpair : ‖z m‖ ≤ n / δ * ‖z i‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm n]
      exact ((div_lt_iff₀ hn).mp hlarge).le
    have hsum : ‖∑ i, z i‖ ≤ n * ‖z m‖ := by
      simpa only [sum_const, card_univ, nsmul_eq_mul, n] using
        norm_sum_le_of_le (f := z) (n := fun _ ↦ ‖z m‖) univ hmax
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      ‖∑ i, z i‖ ^ P ≤ (n * ‖z m‖) ^ P := pow_le_pow_left₀ (norm_nonneg _) hsum P
      _ = n ^ P * (‖z m‖ ^ 2 * ‖z m‖ ^ (P - 2)) := by
        rw [mul_pow, ← pow_add, Nat.add_sub_of_le hP]
      _ ≤ n ^ P * ((n / δ * ‖z i‖) ^ 2 * ‖z m‖ ^ (P - 2)) := by gcongr
      _ = n ^ P * (n / δ) ^ 2 * (‖z i‖ ^ 2 * ‖z m‖ ^ (P - 2)) := by
        simp only [mul_pow, mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans ?_ (single_le_sum (fun _ _ ↦ by positivity) (mem_univ i))
        apply single_le_sum _ (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm, hm⟩)
        exact fun _ _ ↦ by positivity

/-- For finite nonempty `ι` and `Ω`, a natural `r ≥ 1` and nonnegative real weights `g`,
the uniform average over `Ω` of `g` times the `r`th power of the norm of a sum of complex
functions is at most `card ι ^ r` times the sum of the corresponding averages for each
function. Apply `pow_sum_le_card_mul_sum_pow` at each sample. -/
public theorem grouped (ι Ω : Type) [Fintype ι] [Nonempty ι] [Fintype Ω] [Nonempty Ω]
    (r : ℕ) (hr : 1 ≤ r) (g : Ω → ℝ) (hg : ∀ w, 0 ≤ g w) (z : ι → Ω → ℂ) :
    (𝔼 w, g w * ‖∑ i, z i w‖ ^ r) ≤
      (Fintype.card ι : ℝ) ^ r * ∑ i, 𝔼 w, g w * ‖z i w‖ ^ r := by
  rw [← expect_sum_comm, mul_expect, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, div_le_div_iff_of_pos_right (by positivity)]
  refine sum_le_sum fun w _ ↦ ?_
  rw [← mul_sum, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hg w)
  have h := pow_sum_le_card_mul_sum_pow (s := univ) (f := fun i ↦ ‖z i w‖)
    (fun _ _ ↦ norm_nonneg _) (r - 1)
  rw [Nat.sub_add_cancel hr, card_univ] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) r).trans (h.trans ?_)
  have hc : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (Nat.sub_le _ _)) (by positivity)

end VinogradovMeanValue.Broad
