/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ParatransgenicBaitsHeterogeneous

/-! # Targeted paratransgenic baits on two classes

The parameters have blood-meal fraction $p = 1/2$, so that baits matter, and two classes of half
the humans each with attractiveness $2$ and $1$. With one human, caps $1$ and a budget of $3/2$
baits, the examples check that the greedy allocation $(1, 1/2)$ minimizes the reproduction number
with targeted baits, that the allocation $(1/2, 1)$, which is not greedy, does not, and that the
disease-free state is an equilibrium with attractiveness classes.
-/

namespace DomainsTest.Biology.Epidemiology.ParatransgenicBaitsHeterogeneous

open Domains.Biology.Epidemiology.ParatransgenicBaits Set

private noncomputable def P₁ : Params where
  a := 1
  b := 1
  c := 1
  m := 1
  p := 1 / 2
  x := 3 / 2
  γ := 1
  θ := 0
  δ := 1
  μ := 1
  τ := 1
  a_pos := one_pos
  b_pos := one_pos
  c_pos := one_pos
  m_pos := one_pos
  p_pos := by norm_num
  p_le_one := by norm_num
  x_nonneg := by norm_num
  γ_nonneg := zero_le_one
  θ_nonneg := le_rfl
  δ_pos := one_pos
  μ_pos := one_pos
  τ_nonneg := zero_le_one

private noncomputable def cl₁ : Classes (Fin 2) where
  n := fun _ => 1 / 2
  k := ![2, 1]
  n_pos := fun _ => by norm_num
  sum_n := by norm_num
  k_pos := fun i => by fin_cases i <;> simp

private theorem k_injective : Function.Injective cl₁.k := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [cl₁]

private noncomputable def N₁ : Ioi (0 : ℝ) := ⟨1, one_pos⟩

private noncomputable def greedyB : Fin 2 → Ici (0 : ℝ) := ![⟨1, zero_le_one⟩, ⟨1 / 2, by norm_num⟩]

private noncomputable def otherB : Fin 2 → Ici (0 : ℝ) := ![⟨1 / 2, by norm_num⟩, ⟨1, zero_le_one⟩]

private theorem isAllocation_greedyB : IsAllocation ![1, 1] (N₁ * P₁.x) greedyB := by
  rw [IsAllocation]
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [greedyB]
  · simp [greedyB, N₁, P₁]; norm_num

private theorem isAllocation_otherB : IsAllocation ![1, 1] (N₁ * P₁.x) otherB := by
  rw [IsAllocation]
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [otherB]
  · simp [otherB, N₁, P₁]; norm_num

private theorem greedy_greedyB : IsGreedy cl₁.k ![1, 1] greedyB := by
  rw [IsGreedy]
  intro i j hk _
  fin_cases i <;> fin_cases j <;> simp_all [cl₁, greedyB]

private theorem not_greedy_otherB : ¬ IsGreedy cl₁.k ![1, 1] otherB := by
  rw [IsGreedy]
  intro h
  have := h 0 1 (by simp [cl₁]) (by simp [otherB])
  norm_num [otherB] at this

private theorem budget_lt : (N₁ : ℝ) * P₁.x < ∑ i, (![1, 1] : Fin 2 → ℝ) i := by
  simp [N₁, P₁]; norm_num

-- The greedy allocation minimizes the reproduction number with targeted baits.
example : ∀ B', IsAllocation ![1, 1] (N₁ * P₁.x) B' →
    P₁.targetedReproductionNumber cl₁ (baitWeight cl₁ N₁ greedyB) ≤
      P₁.targetedReproductionNumber cl₁ (baitWeight cl₁ N₁ B') :=
  ((P₁.targetedBaits cl₁ (by norm_num [P₁]) k_injective N₁ ![1, 1]
    (fun i => by fin_cases i <;> simp) budget_lt).2.2 greedyB isAllocation_greedyB).2
    greedy_greedyB

-- The allocation `(1/2, 1)` does not.
example : ¬ ∀ B', IsAllocation ![1, 1] (N₁ * P₁.x) B' →
    P₁.targetedReproductionNumber cl₁ (baitWeight cl₁ N₁ otherB) ≤
      P₁.targetedReproductionNumber cl₁ (baitWeight cl₁ N₁ B') := fun h =>
  not_greedy_otherB (((P₁.targetedBaits cl₁ (by norm_num [P₁]) k_injective N₁ ![1, 1]
    (fun i => by fin_cases i <;> simp) budget_lt).2.2 otherB isAllocation_otherB).1 h)

-- The disease-free state is an equilibrium with attractiveness classes.
example : P₁.IsEquilibriumHet cl₁ 0 0 (P₁.removedFractionHet cl₁) :=
  (P₁.equilibria_heterogeneous cl₁).1

end DomainsTest.Biology.Epidemiology.ParatransgenicBaitsHeterogeneous
