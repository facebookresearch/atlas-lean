/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the large outbreaks of the SIR epidemic

The hypotheses of `eventually_epidemicProb_large_of_one_lt_R0` hold for the random simple graph in
which every vertex has degree `4`, with one initial infective, no initially recovered vertex and
rates `β = ρ = 1`: there `R₀ = 3 / 2`.
-/

namespace ConfigurationModelSIRLargeOutbreakTest

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

/-- Every vertex has degree `4`. -/
def d (n : ℕ) (_ : Fin n) : ℕ := 4

/-- Vertex `0` is infective and the others are susceptible. -/
def x₀ (n : ℕ) (i : Fin n) : Fin 3 := if (i : ℕ) = 0 then 1 else 0

/-- The degree law concentrated at `4`. -/
def p (k : ℕ) : ℝ := if k = 4 then 1 else 0

/-- The SIR rate matrix is a rate matrix for nonnegative rates. -/
theorem isRateMatrix_sir {n : ℕ} (M : Fin n → Fin n → ℕ) {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) :
    IsRateMatrix (sirRateMatrix M β ρ) where
  nonneg_of_ne x y h := by
    rw [sirRateMatrix, ite_eq_right h.symm, jumpRate]
    refine sum_nonneg fun i _ => add_nonneg ?_ ?_
    · split_ifs
      · exact mul_nonneg hβ (sum_nonneg fun j _ => by split_ifs <;> positivity)
      · exact le_rfl
    · split_ifs
      · exact hρ
      · exact le_rfl
  sum_row x := by
    rw [← add_sum_erase _ _ (mem_univ x)]
    have h : ∀ y ∈ univ.erase x, sirRateMatrix M β ρ x y = jumpRate M β ρ x y := fun y hy => by
      rw [sirRateMatrix, ite_eq_right (ne_of_mem_erase hy)]
    rw [sum_congr rfl h, sirRateMatrix, ite_eq_left rfl, neg_add_cancel]

theorem count_zero (n : ℕ) : count 0 (x₀ (n + 1)) = n := by
  have h : (univ.filter fun i : Fin (n + 1) => x₀ (n + 1) i = 0) = univ.erase 0 := by
    ext i
    rw [Finset.mem_filter, mem_erase]
    simp only [mem_univ, true_and, and_true]
    unfold x₀
    split_ifs with h
    · exact ⟨fun h1 => absurd h1 (by decide), fun h1 => absurd (Fin.ext h) h1⟩
    · exact ⟨fun _ h1 => h (by rw [h1]; rfl), fun _ => rfl⟩
  rw [count, h, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]

theorem count_one (n : ℕ) : count 1 (x₀ (n + 1)) = 1 := by
  have h : (univ.filter fun i : Fin (n + 1) => x₀ (n + 1) i = 1) = {0} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [mem_univ, true_and]
    unfold x₀
    split_ifs with h
    · exact ⟨fun _ => Fin.ext h, fun _ => rfl⟩
    · exact ⟨fun h1 => absurd h1 (by decide), fun h1 => absurd (by rw [h1]; rfl) h⟩
  rw [count, h, card_singleton]

theorem count_two (n : ℕ) : count 2 (x₀ n) = 0 := by
  rw [count, card_eq_zero, filter_eq_empty_iff]
  intro i _
  unfold x₀
  split_ifs <;> decide

theorem degreeSum_eq (n : ℕ) (c : Fin 3) : degreeSum (d n) (x₀ n) c = count c (x₀ n) * 4 := by
  simp [degreeSum, d, count]

theorem conditions : Conditions d x₀ p 1 0 0 4 4 4 0 0 1 := by
  have h0 : Tendsto (fun n : ℕ => (count 0 (x₀ n) : ℝ) / n) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [count_zero, Nat.cast_add, Nat.cast_one]
    exact tendsto_natCast_div_add_atTop 1
  have h1 : Tendsto (fun n : ℕ => (count 1 (x₀ n) : ℝ) / n) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [count_one, Nat.cast_add, Nat.cast_one]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => (count 2 (x₀ n) : ℝ) / n) atTop (𝓝 0) := by
    simp only [count_two, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  have hne : ∀ᶠ n : ℕ in atTop, (count 0 (x₀ n) : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [count_zero]
    have : m ≠ 0 := by omega
    exact_mod_cast this
  refine ⟨fun n => ?_, one_pos, h0, h1, h2, fun k => ?_, ?_, ?_, by norm_num, fun k => ?_, ?_,
    by norm_num, ?_, ?_, ?_, ?_, ?_, Or.inr (Or.inl one_pos)⟩
  · simp only [d, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact Even.mul_left (by decide) n
  · unfold p; split_ifs <;> norm_num
  · exact hasSum_ite_eq 4 (1 : ℝ)
  · convert hasSum_ite_eq 4 (4 : ℝ) using 2 with k
    unfold p
    split_ifs with h
    · rw [h]; norm_num
    · simp
  · by_cases hk : k = 4
    · subst hk
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hne] with n hn
      have h : numSDeg (d n) (x₀ n) 4 = count 0 (x₀ n) := by simp [numSDeg, d, count]
      rw [h, div_self hn, p, ite_eq_left rfl]
    · have h : ∀ n, numSDeg (d n) (x₀ n) k = 0 := fun n => by simp [numSDeg, d, Ne.symm hk]
      simp only [h, Nat.cast_zero, zero_div, p, ite_eq_right hk]
      exact tendsto_const_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hne] with n hn
    rw [degreeSum_eq]
    push_cast
    field_simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [d, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  · simpa [degreeSum_eq, mul_div_right_comm] using h0.mul_const 4
  · simpa [degreeSum_eq, mul_div_right_comm] using h1.mul_const 4
  · simpa [degreeSum_eq, mul_div_right_comm] using h2.mul_const 4
  · refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat 4)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have h : maxInfectiveDegree (d n) (x₀ n) ≤ 4 := Finset.sup_le fun i _ => le_rfl
    exact_mod_cast h

theorem one_lt_R0 : 1 < R0 1 4 1 1 p := by
  have h : ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) - 1) * k * p k) = ENNReal.ofReal 12 := by
    rw [tsum_eq_single 4 fun k hk => by simp [p, hk]]
    congr 1
    norm_num [p]
  rw [R0, h, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- With probability bounded below, the epidemic on the random `4`-regular simple graph started
from one vertex leaves at most `n s₀` susceptible vertices at some time, for `s₀` above the
limiting final fraction. -/
example : ∃ θinf ∈ Set.Ioo (0 : ℝ) 1, ∀ s₀ ∈ Set.Ioo (vS 1 p θinf) (vS 1 p 1), ∃ c > 0,
    ∀ᶠ n : ℕ in atTop, c ≤ epidemicProb (d n) true 1 1
      (fun σ => isRateMatrix_sir (mult σ) zero_le_one zero_le_one) (x₀ n) fun path =>
        ∃ t : ℝ≥0, 0 < t ∧ (count 0 (path t) : ℝ) ≤ n * s₀ := by
  obtain ⟨θinf, hθ, -, -, -, -, h⟩ := eventually_epidemicProb_large_of_one_lt_R0 d x₀ p 1 0 4 4 4 0
    1 1 conditions one_pos zero_le_one
    (fun n hn => ⟨⟨0, hn⟩, by simp [x₀], by simp [d]⟩) true
    (fun _ => ⟨16, fun n => le_of_eq (by simp [d]; ring)⟩)
    (fun n σ => isRateMatrix_sir (mult σ) zero_le_one zero_le_one) one_lt_R0
  exact ⟨θinf, hθ, h⟩

end ConfigurationModelSIRLargeOutbreakTest
