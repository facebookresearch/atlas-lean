/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceApproximation
import Mathlib.Tactic

/-!
# At most one exceptional scale

We sample a fixed number of successive scales, raising each to the power 32 to get the
next one. If the minor arc condition fails at two scales, the nearby roots agree for
sufficiently large starting values. The later approximation puts the frequency on a major
arc at the first scale. Thus a unit complex number of infinite order contributes at most
one exceptional term to the sum of norms.
-/

open Finset Filter Real

namespace MathlibExt.Combinatorics.PrimeWalk

/-- The `i`th scale starting at `t`, obtained by iterating the 32nd power. -/
@[expose] public noncomputable def scale (i : ℕ) (t : ℝ) : ℝ := t ^ (32 ^ i : ℕ)

/-- Each fixed iterate of the 32nd power tends to infinity at positive infinity,
by `tendsto_pow_atTop`. -/
public lemma tendsto_scale (i : ℕ) : Tendsto (scale i) atTop atTop :=
  tendsto_pow_atTop (by positivity : (32 ^ i : ℕ) ≠ 0)

variable {t X : ℝ} {z : ℂ}

private lemma near_of_not_minor (h : ¬ Minor X z) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ 0 < orderOf w ∧ (orderOf w : ℝ) ≤ X ^ 512 ∧ ‖z - w‖ < exp (-X) := by
  unfold Minor at h
  push Not at h
  obtain ⟨d, hd, hd', h⟩ := h
  obtain ⟨w, hw, he, hl⟩ := nearby_root z hd
  have ho := orderOf_dvd_of_pow_eq_one he
  exact ⟨w, hw, Nat.pos_of_dvd_of_pos ho hd,
    (show (orderOf w : ℝ) ≤ d by exact_mod_cast Nat.le_of_dvd hd ho).trans hd', hl.trans_lt h⟩

private lemma scale_gap (i j : ℕ) :
    ∀ᶠ t : ℝ in atTop,
      scale i t ^ 512 * scale j t ^ 512 * (2 * exp (-t)) < 1 := by
  let n := 32 ^ i * 512 + 32 ^ j * 512
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (Real.isLittleO_pow_exp_atTop (n := n)).bound (show (0 : ℝ) < 1 / 4 by norm_num)]
    with t ht h
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos ht, abs_of_pos (exp_pos _)] at h
  rw [scale, scale, ← pow_mul, ← pow_mul, ← pow_add, exp_neg, ← mul_assoc,
    ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  change t ^ n * 2 < _
  linarith [exp_pos t]

private lemma scale_lower (ht : 1 ≤ t) (i : ℕ) : t ≤ scale i t := by
  exact le_self_pow₀ ht (by positivity : (32 ^ i : ℕ) ≠ 0)

/-- For two fixed indices in increasing order, at every sufficiently large starting
value failure of the minor arc condition for the same frequency at both scales implies
the major arc condition at the first scale. -/
public theorem major_of_two {i j : ℕ} (hij : i < j) :
    ∀ᶠ t : ℝ in atTop, ∀ z : ℂ, ¬ Minor (scale i t) z →
      ¬ Minor (scale j t) z → Major (scale i t) z := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), scale_gap i j] with t ht hg
  intro z hi hj
  obtain ⟨u, hu, hd, hd', hi'⟩ := near_of_not_minor hi
  obtain ⟨v, hv, he, he', hj'⟩ := near_of_not_minor hj
  have hl : ‖u - v‖ ≤ 2 * exp (-t) := by
    have h₁ := exp_le_exp.mpr (neg_le_neg (scale_lower ht i))
    have h₂ := exp_le_exp.mpr (neg_le_neg (scale_lower ht j))
    rw [norm_sub_rev u v, show v - u = (z - u) - (z - v) by ring]
    linarith [norm_sub_le (z - u) (z - v)]
  have heq : u = v := by
    apply roots_agree (Nat.mul_pos hd he) hu hv
    · rw [pow_mul, pow_orderOf_eq_one, one_pow]
    · rw [Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    refine lt_of_le_of_lt ?_ hg
    rw [Nat.cast_mul]
    exact mul_le_mul (mul_le_mul hd' he' (Nat.cast_nonneg _) (by positivity))
      hl (norm_nonneg _) (by positivity)
  refine ⟨u, hu, hd, hd', ?_⟩
  rw [heq]
  refine hj'.le.trans (exp_le_exp.mpr (neg_le_neg ?_))
  rw [scale, scale, ← pow_mul, ← pow_succ]
  exact pow_le_pow_right₀ ht (Nat.pow_le_pow_right (by decide) hij)


/-- At an infinite order unit complex number, for every fixed number `K` of scales
the sum of the first `K` norms of twists is at most three for all sufficiently large
starting values. The threshold may depend on the frequency and on `K`. -/
public theorem scales_bound (hz : ‖z‖ = 1) (hn : ¬ IsOfFinOrder z) (K : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∑ i ∈ range K, ‖twist (scale i t) z‖ ≤ 3 := by
  classical
  let ε := ((K : ℝ) + 1)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  let good (t : ℝ) (i : ℕ) := Major (scale i t) z ∨ Minor (scale i t) z
  have h₁ : ∀ᶠ t : ℝ in atTop, ∀ i ∈ range K, ‖twist (scale i t) z‖ ≤ 2 ∧
      (good t i → ‖twist (scale i t) z‖ ≤ ε) := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    filter_upwards [(tendsto_scale i).eventually twist_le_two,
      (tendsto_scale i).eventually (small_on_arcs hz hn hε)] with t h h'
    exact ⟨h hz, h'⟩
  have h₂ : ∀ᶠ t : ℝ in atTop, ∀ i ∈ range K, ∀ j ∈ range K,
      i < j → ¬ good t i → good t j := by
    refine (eventually_all_finset _).mpr fun i _ =>
      (eventually_all_finset _).mpr fun j _ => ?_
    by_cases hij : i < j
    · filter_upwards [major_of_two hij] with t h
      intro _ hi
      exact Or.inr (by
        by_contra hj
        exact hi (.inl (h z (fun hh => hi (.inr hh)) hj)))
    exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [h₁, h₂] with t h ht
  have hc : ((range K).filter fun i => ¬good t i).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    exact le_antisymm (not_lt.mp (fun h => hi' (ht j hj i hi h hj')))
      (not_lt.mp (fun h => hj' (ht i hi j hj h hi')))
  rw [← sum_filter_add_sum_filter_not (range K) (good t)]
  calc
    _ ≤ (∑ _i ∈ (range K).filter (good t), ε) +
        ∑ _i ∈ (range K).filter (fun i => ¬good t i), (2 : ℝ) := by
      apply add_le_add
      · exact sum_le_sum fun i hi => (h i (mem_filter.mp hi).1).2 (mem_filter.mp hi).2
      exact sum_le_sum fun i hi => (h i (mem_filter.mp hi).1).1
    _ ≤ ((K : ℝ) + 1) * ε + 1 * 2 := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hl := card_filter_le (range K) (good t)
      rw [card_range] at hl
      have hl' : (↑((range K).filter (good t)).card : ℝ) ≤ K := by exact_mod_cast hl
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by linarith) hε.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num)
    _ = 3 := by unfold ε; rw [mul_inv_cancel₀ (by positivity)]; norm_num

end MathlibExt.Combinatorics.PrimeWalk
