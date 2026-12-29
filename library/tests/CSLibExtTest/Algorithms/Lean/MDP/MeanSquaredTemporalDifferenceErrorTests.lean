/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.MeanSquaredTemporalDifferenceError
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the minimizer of the mean squared temporal-difference error

Every hypothesis of the theorems is proved in these tests.

* On two states whose next state is uniform, with weights $1/2$, reward $(1, 0)$ and discount
  $1/2$: the minimizer of the loss is $(7/5, 3/5)$, and it is the only one; the value is
  $(3/2, 1/2)$ and does not minimize the loss; both have the weighted sum $1$; the minimizer solves
  the equation for reversible chains.
* On three states, the first moving to the second or the third with probability $1/2$ each and
  both moving back to the first, with weights $1$, reward $(1, 2, 2)$ and discount $1/2$: the value
  is $(8/3, 10/3, 10/3)$ and it minimizes the loss.
-/

open Matrix
open Cslib.Algorithms.Lean.MarkovDecision.MeanSquaredTDError
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (mrpValue eq_mrpValue)

/-! ### Two states with a uniform next state -/

-- The chain on two states whose next state is uniform.
private noncomputable abbrev coin : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1 / 2

-- Weights `1/2` on both states.
private noncomputable abbrev half : Fin 2 → ℝ := fun _ => 1 / 2

-- The chain is stochastic.
private lemma coin_mem : coin ∈ rowStochastic ℝ (Fin 2) :=
  mem_rowStochastic_iff_sum.2 ⟨fun _ _ => by norm_num, fun _ => by
    simp only [coin, Fin.sum_univ_two]; norm_num⟩

-- The weights are stationary.
private lemma half_stat : half ᵥ* coin = half := by
  funext u
  simp only [vecMul, dotProduct, Fin.sum_univ_two]
  norm_num

-- The value of the reward `(1, 0)` with discount `1/2`.
private lemma coin_value : mrpValue coin coin_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) ![1, 0] = ![3 / 2, 1 / 2] :=
  (eq_mrpValue coin_mem _ _ fun s => by
    fin_cases s <;> simp [coin, Fin.sum_univ_two] <;> norm_num).symm

-- The minimizer for the reward `(1, 0)` with discount `1/2`.
private lemma coin_isMinOn :
    IsMinOn (meanSquaredTDError coin ![1, 0] (1 / 2) half) Set.univ ![7 / 5, 3 / 5] :=
  (isMinOn_iff coin_mem (fun _ => by norm_num) half_stat _ _ _).2 fun s => by
    fin_cases s <;> simp [coin, half, mulVec, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

example : ∀ V, IsMinOn (meanSquaredTDError coin ![1, 0] (1 / 2) half) Set.univ V →
    V = ![7 / 5, 3 / 5] := fun _ hV =>
  (exists_unique_minimizer coin_mem (fun _ => by norm_num) half_stat
    (by rw [abs_of_pos (by norm_num)]; norm_num) ![1, 0]).unique hV coin_isMinOn

example : ¬ IsMinOn (meanSquaredTDError coin ![1, 0] (1 / 2) half) Set.univ
    (mrpValue coin coin_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      ![1, 0]) := by
  rw [value_isMinOn_iff coin_mem (fun _ => by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)]
  intro h
  have h00 := h 0 0 (by norm_num) (by norm_num)
  rw [coin_value] at h00
  simp [coin, mulVec, dotProduct, Fin.sum_univ_two] at h00
  norm_num at h00

example : ∑ s, half s * ![(7 / 5 : ℝ), 3 / 5] s = 1 ∧
    ∑ s, half s * mrpValue coin coin_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) ![1, 0] s = 1 := by
  have h := minimizer_sum_eq coin_mem (fun _ => by norm_num) half_stat
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ![1, 0] _ coin_isMinOn
  have h1 : ∑ s, half s * ![(7 / 5 : ℝ), 3 / 5] s = 1 := by
    simp [Fin.sum_univ_two]; norm_num
  exact ⟨h1, h ▸ h1⟩

example : ∀ s, (1 + (1 / 2 : ℝ) ^ 2) * ![(7 / 5 : ℝ), 3 / 5] s -
    2 * (1 / 2) * (coin *ᵥ ![7 / 5, 3 / 5]) s = ![(1 : ℝ), 0] s - 1 / 2 * (coin *ᵥ ![1, 0]) s :=
  (isMinOn_iff_of_detailedBalance coin_mem (fun _ => by norm_num) (fun _ _ => rfl) _ _ _).1
    coin_isMinOn

/-! ### Three states whose last two have one successor -/

-- From the first state to the second or the third, and from both back to the first.
private noncomputable abbrev fork : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1 / 2, 1 / 2; 1, 0, 0; 1, 0, 0]

-- The chain is stochastic.
private lemma fork_mem : fork ∈ rowStochastic ℝ (Fin 3) :=
  mem_rowStochastic_iff_sum.2 ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [fork],
    fun i => by fin_cases i <;> norm_num [fork, Fin.sum_univ_three]⟩

-- The value of the reward `(1, 2, 2)` with discount `1/2`.
private lemma fork_value : mrpValue fork fork_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) ![1, 2, 2] = ![8 / 3, 10 / 3, 10 / 3] :=
  (eq_mrpValue fork_mem _ _ fun s => by
    fin_cases s <;> simp [fork, Fin.sum_univ_three] <;> norm_num).symm

example : IsMinOn (meanSquaredTDError fork ![1, 2, 2] (1 / 2) fun _ => 1) Set.univ
    ![8 / 3, 10 / 3, 10 / 3] := by
  rw [← fork_value, value_isMinOn_iff fork_mem (fun _ => by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2), fork_value]
  intro s s' _ hP
  fin_cases s <;> fin_cases s' <;>
    simp_all [fork, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
