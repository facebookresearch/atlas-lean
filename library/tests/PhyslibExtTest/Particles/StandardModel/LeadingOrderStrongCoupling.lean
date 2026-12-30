/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PhyslibExt.Particles.StandardModel.LeadingOrderStrongCoupling

/-!
# Leading-order strong coupling checks

With three flavors the coupling at `100 Λ` is half the coupling at `10 Λ`. Up to sixteen flavors
the coupling is positive and strictly decreasing, and it tends to `0`; with seventeen flavors or
more it is negative. On the logarithmic scale it solves the one-loop equation.
-/

open Filter PhyslibExt.Particles.StandardModel WantedExt.Physics

namespace PhyslibExtTest.Particles.StandardModel.LeadingOrderStrongCoupling

private lemma sq_mem (Λ : Set.Ioi (0 : ℝ)) {c : ℝ} (hc : 1 < c) :
    (c * Λ) ^ 2 ∈ Set.Ioi ((Λ : ℝ) ^ 2) :=
  pow_lt_pow_left₀ (lt_mul_of_one_lt_left Λ.2 hc) (le_of_lt Λ.2) two_ne_zero

private lemma three_flavors (Λ : Set.Ioi (0 : ℝ)) {c : ℝ} (hc : 1 < c) :
    leadingOrderStrongCoupling 3 Λ ⟨(c * Λ) ^ 2, sq_mem Λ hc⟩ =
      4 * Real.pi / (9 * Real.log (c ^ 2)) := by
  have hΛ : (Λ : ℝ) ^ 2 ≠ 0 := (pow_pos Λ.2 2).ne'
  have h : (c * Λ) ^ 2 / (Λ : ℝ) ^ 2 = c ^ 2 := by rw [mul_pow, mul_div_cancel_right₀ _ hΛ]
  rw [leadingOrderStrongCoupling_eq, h, ← mul_div_mul_left (4 * Real.pi) _ three_ne_zero]
  congr 1 <;> push_cast <;> ring

-- Three flavors at `Q = 10 Λ`: the coupling is `4 π / (9 log 100)`.
example (Λ : Set.Ioi (0 : ℝ)) :
    leadingOrderStrongCoupling 3 Λ ⟨(10 * Λ) ^ 2, sq_mem Λ (by norm_num)⟩ =
      4 * Real.pi / (9 * Real.log 100) := by
  rw [three_flavors Λ (by norm_num : (1 : ℝ) < 10)]
  norm_num

-- Three flavors: the coupling at `Q = 100 Λ` is half the coupling at `Q = 10 Λ`.
example (Λ : Set.Ioi (0 : ℝ)) :
    leadingOrderStrongCoupling 3 Λ ⟨(100 * Λ) ^ 2, sq_mem Λ (by norm_num)⟩ =
      leadingOrderStrongCoupling 3 Λ ⟨(10 * Λ) ^ 2, sq_mem Λ (by norm_num)⟩ / 2 := by
  have h : Real.log ((100 : ℝ) ^ 2) = 2 * Real.log ((10 : ℝ) ^ 2) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    norm_num
  rw [three_flavors Λ (by norm_num : (1 : ℝ) < 100), three_flavors Λ (by norm_num : (1 : ℝ) < 10),
    h, div_div]
  ring_nf

private lemma coefficient_pos {n_f : ℕ} (h : n_f ≤ 16) :
    0 < (one_loop_beta_coefficient_three_colors n_f).val := by
  rw [(one_loop_beta_coefficient_three_colors n_f).property]
  have : (n_f : ℝ) ≤ 16 := by exact_mod_cast h
  exact div_pos (by linarith) (by positivity)

-- Up to sixteen flavors the coupling is positive and strictly decreasing.
example {n_f : ℕ} (h : n_f ≤ 16) (Λ : Set.Ioi (0 : ℝ)) :
    (∀ s, 0 < leadingOrderStrongCoupling n_f Λ s) ∧
      StrictAnti (leadingOrderStrongCoupling n_f Λ) := by
  have hb := coefficient_pos h
  have hΛ : (0 : ℝ) < (Λ : ℝ) ^ 2 := pow_pos Λ.2 2
  have hd (s) := mul_pos hb (leadingOrderStrongCoupling_log_pos Λ s)
  refine ⟨fun s => one_div_pos.2 (hd s), fun s s' hs => one_div_lt_one_div_of_lt (hd s) ?_⟩
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos (hΛ.trans s.2) hΛ) (div_lt_div_of_pos_right hs hΛ)) hb

-- Up to sixteen flavors the coupling tends to zero at large momentum.
example {n_f : ℕ} (h : n_f ≤ 16) (Λ : Set.Ioi (0 : ℝ)) :
    Tendsto (leadingOrderStrongCoupling n_f Λ) atTop (nhds 0) := by
  have hs : Tendsto (fun s : Set.Ioi ((Λ : ℝ) ^ 2) => (s : ℝ)) atTop atTop :=
    tendsto_Ioi_atTop.1 tendsto_id
  exact (((Real.tendsto_log_atTop.comp (hs.atTop_div_const (pow_pos Λ.2 2))).const_mul_atTop
    (coefficient_pos h)).inv_tendsto_atTop).congr fun s => (one_div _).symm

-- With seventeen flavors or more the same formula is negative.
example {n_f : ℕ} (h : 17 ≤ n_f) (Λ : Set.Ioi (0 : ℝ)) (s : Set.Ioi ((Λ : ℝ) ^ 2)) :
    leadingOrderStrongCoupling n_f Λ s < 0 := by
  have : (17 : ℝ) ≤ n_f := by exact_mod_cast h
  rw [leadingOrderStrongCoupling_eq]
  exact div_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_neg_of_pos (by linarith) (leadingOrderStrongCoupling_log_pos Λ s))

-- On the scale `t = log s` any extension of the coupling solves `A' = -b₀ A²` on the domain.
example (n_f : ℕ) (Λ : Set.Ioi (0 : ℝ)) (A : ℝ → ℝ)
    (hA : ∀ s : Set.Ioi ((Λ : ℝ) ^ 2), A s = leadingOrderStrongCoupling n_f Λ s)
    {t : ℝ} (ht : (Λ : ℝ) ^ 2 < Real.exp t) :
    HasDerivAt (fun u => A (Real.exp u))
      (-(one_loop_beta_coefficient_three_colors n_f).val * A (Real.exp t) ^ 2) t := by
  have hΛ : (0 : ℝ) < (Λ : ℝ) ^ 2 := pow_pos Λ.2 2
  have key (u : ℝ) (hu : (Λ : ℝ) ^ 2 < Real.exp u) : A (Real.exp u) =
      ((one_loop_beta_coefficient_three_colors n_f).val * (u - Real.log ((Λ : ℝ) ^ 2)))⁻¹ := by
    rw [hA ⟨Real.exp u, hu⟩, leadingOrderStrongCoupling,
      Real.log_div (Real.exp_pos u).ne' hΛ.ne', Real.log_exp, one_div]
  have hne := leadingOrderStrongCoupling_denominator_ne_zero n_f Λ ⟨Real.exp t, ht⟩
  rw [Real.log_div (Real.exp_pos t).ne' hΛ.ne', Real.log_exp] at hne
  have hd := (((hasDerivAt_id t).sub_const (Real.log ((Λ : ℝ) ^ 2))).const_mul
    (one_loop_beta_coefficient_three_colors n_f).val).inv hne
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Real.continuous_exp.continuousAt.eventually (lt_mem_nhds ht)] with u hu
    exact key u hu
  · rw [key t ht, inv_pow, mul_one, id, neg_div, neg_mul, div_eq_mul_inv]

end PhyslibExtTest.Particles.StandardModel.LeadingOrderStrongCoupling
