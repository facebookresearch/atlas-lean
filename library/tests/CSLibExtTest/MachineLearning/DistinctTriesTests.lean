/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DistinctTries

/-!
# Tests for distinct tries

One answer; two answers with weights $1/3$ and $2/3$; equal positive weights on $n\ge1$ answers; and
two nonuniform laws on four answers. For $(1/2,1/4,1/8,1/8)$ the probability of hitting the last
answer in two distinct tries is at least $15/64$. The mean number of independent tries uses the mean
$1/q_i$ of the geometric law with parameter $q_i$.
-/

open Cslib.MachineLearning.DistinctTries Finset

namespace DistinctTriesTests

/-! ### One answer -/

-- With one answer, it comes at the first try.
example (a : ℝ) (ha : 0 < a) : meanTries (fun _ : Fin 1 => a) 0 = 1 := by
  rw [(triesLaw_before (q := fun _ : Fin 1 => a) fun _ => ha).2.2 0]
  simp

/-! ### Two answers -/

-- With weights `1/3` and `2/3`, the second answer comes first with probability `2/3`, and the
-- answers come after `5/3` and `4/3` tries on average.
example : (∑ τ : Equiv.Perm (Fin 2), triesLaw ![1 / 3, 2 / 3] τ *
      (if τ.symm 1 < τ.symm 0 then 1 else 0)) = 2 / 3 ∧
    meanTries ![1 / 3, 2 / 3] 0 = 5 / 3 ∧ meanTries ![1 / 3, 2 / 3] 1 = 4 / 3 := by
  have hq : ∀ i, (0 : ℝ) < ![1 / 3, 2 / 3] i := by
    intro i
    fin_cases i <;> norm_num
  obtain ⟨-, h2, h3⟩ := triesLaw_before hq
  refine ⟨?_, ?_, ?_⟩
  · rw [h2 0 1 (by decide)]
    norm_num
  · rw [h3 0, sum_erase_eq_sub (mem_univ 0), Fin.sum_univ_two]
    norm_num
  · rw [h3 1, sum_erase_eq_sub (mem_univ 1), Fin.sum_univ_two]
    norm_num

/-! ### Equal weights -/

-- With equal weights on `n ≥ 1` answers, every answer comes after `(n + 1)/2` tries on average,
-- and so does the right answer of a calibrated model.
example {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    meanTries (fun _ : Fin n => 1 / (n : ℝ)) i = (n + 1) / 2 ∧
    ∑ j, 1 / (n : ℝ) * meanTries (fun _ : Fin n => 1 / (n : ℝ)) j = (n + 1) / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : ∀ j : Fin n, (0 : ℝ) < (fun _ : Fin n => 1 / (n : ℝ)) j := fun _ => by positivity
  have h3 := (triesLaw_before hq).2.2
  have hi : ∀ j : Fin n, meanTries (fun _ : Fin n => 1 / (n : ℝ)) j = (n + 1) / 2 := by
    intro j
    rw [h3 j, sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hn]
    field_simp
    ring
  refine ⟨hi i, ?_⟩
  simp only [hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ### Halving weights -/

-- The weights `(1/2, 1/4, 1/8, 1/8)`.
private theorem halving_pos : ∀ i, (0 : ℝ) < ![1 / 2, 1 / 4, 1 / 8, 1 / 8] i := by
  intro i
  fin_cases i <;> norm_num

-- A calibrated model with these weights needs `263/120` distinct tries on average, against `4`
-- independent tries and `15/8` tries in the best order, which tries the answers in this order; and
-- `263/120 ≤ 2 · 15/8 - 1`.
example : ∑ i, ![1 / 2, 1 / 4, 1 / 8, 1 / 8] i * meanTries ![1 / 2, 1 / 4, 1 / 8, 1 / 8] i =
      263 / 120 ∧
    ∑ i, ![(1 : ℝ) / 2, 1 / 4, 1 / 8, 1 / 8] i * (1 / ![(1 : ℝ) / 2, 1 / 4, 1 / 8, 1 / 8] i) = 4 ∧
    orderCost ![1 / 2, 1 / 4, 1 / 8, 1 / 8] 1 = 15 / 8 ∧
    orderCost ![1 / 2, 1 / 4, 1 / 8, 1 / 8] 1 ≤ 263 / 120 ∧
    (263 / 120 : ℝ) ≤ 2 * orderCost ![1 / 2, 1 / 4, 1 / 8, 1 / 8] 1 - 1 := by
  obtain ⟨h1, h3, h4⟩ := calibrated_tries halving_pos
  have hET : ∑ i, ![1 / 2, 1 / 4, 1 / 8, 1 / 8] i * meanTries ![1 / 2, 1 / 4, 1 / 8, 1 / 8] i =
      263 / 120 := by
    rw [h1]
    simp only [sum_erase_eq_sub (mem_univ _), Fin.sum_univ_four]
    norm_num
  have hcost : orderCost ![1 / 2, 1 / 4, 1 / 8, 1 / 8] 1 = 15 / 8 := by
    simp only [orderCost, Fin.sum_univ_four, Equiv.Perm.coe_one, id]
    norm_num
  have hanti : Antitone (![(1 : ℝ) / 2, 1 / 4, 1 / 8, 1 / 8] ∘ (1 : Equiv.Perm (Fin 4))) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  refine ⟨hET, by simp only [Fin.sum_univ_four]; norm_num, hcost, hET ▸ h4 1 hanti, ?_⟩
  have := h3 1
  rw [hET] at this
  simp only [Fin.sum_univ_four] at this
  norm_num at this
  linarith

-- With these weights the last answer comes after fewer than `8` distinct tries on average, and two
-- distinct tries hit it with probability at least `15/64`, the probability for two independent
-- tries.
example : meanTries ![1 / 2, 1 / 4, 1 / 8, 1 / 8] 3 < 8 ∧
    (15 / 64 : ℝ) ≤ ∑ τ : Equiv.Perm (Fin 4), triesLaw ![1 / 2, 1 / 4, 1 / 8, 1 / 8] τ *
      (if ∃ m : Fin 4, (m : ℕ) < 2 ∧ τ m ∈ ({3} : Finset (Fin 4)) then 1 else 0) ∧
    ∑ x : Fin 2 → Fin 4, (∏ t, ![(1 : ℝ) / 2, 1 / 4, 1 / 8, 1 / 8] (x t)) *
      (if ∃ t, x t ∈ ({3} : Finset (Fin 4)) then 1 else 0) = 15 / 64 := by
  obtain ⟨-, h2, h4, h5⟩ := meanTries_le halving_pos
  have hsum : ∑ j, ![(1 : ℝ) / 2, 1 / 4, 1 / 8, 1 / 8] j = 1 := by
    simp only [Fin.sum_univ_four]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have := ((h2 3).2 (by norm_num))
    rw [hsum] at this
    norm_num at this
    exact this
  · have := h4 {3} 2
    rw [hsum] at this
    norm_num at this ⊢
    exact this
  · rw [h5, hsum]
    norm_num

/-! ### Weights concentrated on one answer -/

-- With weights `(97/100, 1/100, 1/100, 1/100)`, the likely answer comes after `101/98` tries on
-- average, and a calibrated model needs `2669/2450` distinct tries on average, against `4`
-- independent tries.
example : meanTries ![97 / 100, 1 / 100, 1 / 100, 1 / 100] 0 = 101 / 98 ∧
    ∑ i, ![97 / 100, 1 / 100, 1 / 100, 1 / 100] i *
      meanTries ![97 / 100, 1 / 100, 1 / 100, 1 / 100] i = 2669 / 2450 ∧
    ∑ i, ![(97 : ℝ) / 100, 1 / 100, 1 / 100, 1 / 100] i *
      (1 / ![(97 : ℝ) / 100, 1 / 100, 1 / 100, 1 / 100] i) = 4 := by
  have hq : ∀ i, (0 : ℝ) < ![97 / 100, 1 / 100, 1 / 100, 1 / 100] i := by
    intro i
    fin_cases i <;> norm_num
  obtain ⟨-, -, h3⟩ := triesLaw_before hq
  obtain ⟨h1, -⟩ := calibrated_tries hq
  refine ⟨?_, ?_, by simp only [Fin.sum_univ_four]; norm_num⟩
  · rw [h3 0, sum_erase_eq_sub (mem_univ _), Fin.sum_univ_four]
    norm_num
  · rw [h1]
    simp only [sum_erase_eq_sub (mem_univ _), Fin.sum_univ_four]
    norm_num

end DistinctTriesTests
