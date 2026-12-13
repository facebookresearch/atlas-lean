/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.AntitoneSeriesWeights
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Dyadic and irregular condensation, sparse weights and counterexamples -/

open Finset Set Filter Real

namespace AntitoneSeriesWeightsTest

-- Lebl I v6.3, §2.5, Exercise 2.5.15, p. 99. Both displayed sums start at one; f(0)
-- is unused and need not be positive. Mathlib supplies the condensation equivalence.
example (f : ℕ → ℝ) (hp : ∀ n ≥ 1, 0 < f n) (hf : AntitoneOn f (Set.Ici 1)) :
    Summable (fun n : ℕ ↦ f (n + 1)) ↔
      Summable (fun n : ℕ ↦ (2 : ℝ) ^ (n+1) * f (2 ^ (n+1))) := by
  have h := summable_condensed_iff_of_eventually_nonneg (f := f)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ (hp n hn).le⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ hf (hn : n ∈ Set.Ici 1) (by change 1 ≤ n + 1; omega)
      (Nat.le_succ n)⟩)
  exact (summable_nat_add_iff 1).trans (h.symm.trans (summable_nat_add_iff 1).symm)

private def spike (n : ℕ) : ℝ := if n = 3 then 8 else 0

-- A weight of 8 at index 3 has optimal constant 2, not its pointwise maximum 8.
example (C : ℝ) (hC : 0 ≤ C) :
    (∀ f : ℕ → ℝ, Antitone f → (∀ i, 0 ≤ f i) → Summable f →
      Summable (fun i ↦ spike i * f i) ∧ (∑' i, spike i * f i) ≤ C * ∑' i, f i) ↔ 2 ≤ C := by
  rw [antitone_weight_bound_iff_prefix (fun n ↦ by dsimp [spike]; split <;> norm_num) hC]
  constructor
  · intro h; have H := h 4; norm_num [spike, sum_range_succ] at H; linarith
  · intro h n
    simp only [spike, sum_ite_eq', Finset.mem_range]
    split_ifs with hn
    · have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_le_mul_of_nonneg_left hn' hC]
    · positivity

-- This weight has no bound on initial averages. Even strict positivity and strict decrease
-- of the input do not restore preservation.
example : ∃ g : ℕ → ℝ, StrictAnti g ∧ (∀ i, 0 < g i) ∧ Summable g ∧
    ¬ Summable (fun i : ℕ ↦ (i : ℝ) ^ 2 * g i) := by
  apply exists_strictAnti_not_summable_weight_of_unbounded_prefix (fun i ↦ sq_nonneg (i : ℝ))
  intro C hC
  obtain ⟨n, hn⟩ := exists_nat_gt (C + 2)
  refine ⟨n+1, ?_⟩
  have lower := single_le_sum (f := fun i : ℕ ↦ (i : ℝ) ^ 2) (fun i _ ↦ sq_nonneg _)
    (show n ∈ range (n+1) by simp)
  push_cast
  nlinarith [mul_pos (show 0 < (n : ℝ) by linarith) (show 0 < (n : ℝ) - C - 2 by linarith)]

private def grid (n : ℕ) := (n/2)^2 + n

private theorem grid_inc : StrictMono grid := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact Nat.add_lt_add_of_le_of_lt (Nat.pow_le_pow_left (Nat.div_le_div_right (Nat.le_succ k)) 2)
    (Nat.lt_succ_self k)

-- Gaps alternate between 1 and growing values. This grid nevertheless condenses every
-- decreasing nonnegative input; Mathlib's consecutive-gap sufficient condition fails.
example : (∀ f : ℕ → ℝ, Antitone f → (∀ n, 0 ≤ f n) →
    (Summable (fun k ↦ ((grid (k+1) : ℝ) - grid k) * f (grid k)) ↔ Summable f)) ∧
    ¬ ∃ B : ℕ, SuccDiffBounded B grid := by
  constructor
  · apply (universal_condensation_iff_endpoint_bound grid (by decide) grid_inc).2
    refine ⟨4, by norm_num, fun k ↦ ?_⟩
    have hq : (k+1)/2 ≤ k/2+1 := by omega
    have H : grid (k+1) ≤ 4 * (grid k + 1) := by
      dsimp [grid]; nlinarith [Nat.pow_le_pow_left hq 2, Nat.le_of_lt_succ (Nat.lt_succ_self (k/2))]
    exact_mod_cast H
  · rintro ⟨B, h⟩
    have H := h (2*B)
    have he : grid (2*B) = B^2 + 2*B := by simp [grid]
    have ho : grid (2*B+1) = B^2 + 2*B+1 := by
      simp only [grid, show (2*B+1)/2 = B by omega]; omega
    have he' : grid (2*B+2) = B^2 + 2*B+1 + (2*B+2) := by
      simp only [grid, show (2*B+2)/2 = B+1 by omega]; ring
    rw [he', ho, he] at H
    simp at H
    omega

private def runaway : ℕ → ℕ
  | 0 => 0
  | k+1 => (k+2) * (runaway k+1)

-- Endpoint ratios k+2 really do rule out a condensation test for every input.
example : ¬ ∀ f : ℕ → ℝ, Antitone f → (∀ n, 0 ≤ f n) →
    (Summable (fun k ↦ ((runaway (k+1) : ℝ) - runaway k) * f (runaway k)) ↔ Summable f) := by
  have hi : StrictMono runaway := strictMono_nat_of_lt_succ (fun k ↦ by
    change runaway k < (k+2) * (runaway k+1); nlinarith)
  rw [universal_condensation_iff_endpoint_bound runaway rfl hi]
  rintro ⟨C, _, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have H := h k
  simp only [runaway, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at H
  have hp : 0 < (runaway k : ℝ) + 1 := by positivity
  linarith [(mul_le_mul_iff_left₀ hp).mp H]

end AntitoneSeriesWeightsTest
