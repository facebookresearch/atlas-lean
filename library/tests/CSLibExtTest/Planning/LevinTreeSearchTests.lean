/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.LevinTreeSearch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Tests for Levin tree search

The examples bound the nodes of cost at most that of a goal of depth 10 and probability
$(9/10)^{10}$ by $31$, bound the nodes of cost at most $4$ for a policy on infinitely many
actions, count the nodes of cost at most $7/2$ on a single chain, and check that no node has cost
at most $1/2$ and that at most one node has cost at most $1$. Every hypothesis is proved.
-/

open scoped NNReal ENNReal

namespace Cslib.Planning.LevinTreeSearch

-- The policy on two actions that gives the first action weight 9/10 at every node.
private noncomputable def nineTenths : List (Fin 2) → Fin 2 → ℝ≥0 :=
  fun _ a => if a = 0 then 9 / 10 else 1 / 10

private theorem nineTenths_sum (n : List (Fin 2)) (s : Finset (Fin 2)) :
    ∑ a ∈ s, nineTenths n a ≤ 1 := by
  calc ∑ a ∈ s, nineTenths n a ≤ ∑ a, nineTenths n a :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
    _ = 1 := by
        rw [Fin.sum_univ_two]
        simp only [nineTenths, Fin.isValue, ↓reduceIte, one_ne_zero]
        rw [← NNReal.coe_inj]
        push_cast
        norm_num

private theorem nineTenths_replicate (k : ℕ) :
    pathProb nineTenths (List.replicate k 0) = (9 / 10) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, pathProb, ih, pow_succ, mul_comm]
    simp [nineTenths]

/-- With two actions and a policy that gives the right action weight $9/10$ at each of $10$ steps,
the goal has probability $(9/10)^{10}$ and at most $\lfloor 11/(9/10)^{10} \rfloor = 31$ nodes have
cost at most that of the goal. -/
example : pathProb nineTenths (List.replicate 10 0) = (9 / 10) ^ 10 ∧
    ⌊((10 + 1 : ℝ≥0) / (9 / 10) ^ 10)⌋₊ = 31 ∧
    {n | levinCost nineTenths n ≤ levinCost nineTenths (List.replicate 10 0)}.ncard ≤ 31 := by
  have hP := nineTenths_replicate 10
  have hfloor : ⌊((10 + 1 : ℝ≥0) / (9 / 10) ^ 10)⌋₊ = 31 := by
    rw [Nat.floor_eq_iff bot_le, ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe]
    push_cast
    norm_num
  refine ⟨hP, hfloor, ?_⟩
  have h := (levinCost_le_of_select nineTenths nineTenths_sum
    (fun n => n = List.replicate 10 0) (g := List.replicate 10 0) rfl).2
    (by rw [hP]; positivity)
  rw [hP, List.length_replicate] at h
  push_cast at h
  rwa [hfloor] at h

-- A policy on infinitely many actions: action `a` has weight `(1/2)^(a+1)` at every node.
private noncomputable def halves : List ℕ → ℕ → ℝ≥0 := fun _ a => (1 / 2) ^ (a + 1)

private theorem halves_sum (n : List ℕ) (s : Finset ℕ) : ∑ a ∈ s, halves n a ≤ 1 := by
  have hsub : s ⊆ Finset.range (s.sup id + 1) := fun a ha =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha))
  calc ∑ a ∈ s, halves n a ≤ ∑ a ∈ Finset.range (s.sup id + 1), halves n a :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ 1 := by
        rw [← NNReal.coe_le_coe]
        push_cast
        simp only [halves, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        have h := geom_sum_Ico_le_of_lt_one (x := (1 / 2 : ℝ)) (m := 0)
          (n := s.sup id + 1) (by norm_num) (by norm_num)
        rw [Nat.Ico_zero_eq_range] at h
        simp only [pow_succ]
        rw [← Finset.sum_mul]
        norm_num at h ⊢
        linarith

/-- With infinitely many actions, action $a$ of weight $(1/2)^{a+1}$ at every node, the nodes of
cost at most $4$ are finitely many, at most $4$. -/
example : {n : List ℕ | levinCost halves n ≤ (4 : ℝ≥0)}.Finite ∧
    {n : List ℕ | levinCost halves n ≤ (4 : ℝ≥0)}.ncard ≤ 4 := by
  obtain ⟨-, hfin, hcard⟩ := levinCost_mono_and_ncard_le halves halves_sum 4
  exact ⟨hfin, by simpa using hcard⟩

/-- On a single chain of weight $1$, exactly $3$ nodes have cost at most $7/2$. -/
example : {n : List Unit | levinCost (fun _ _ => 1) n ≤ ((7 / 2 : ℝ≥0) : ℝ≥0∞)}.ncard = 3 := by
  rw [ncard_eq_floor_and_probability_order.2.1]
  rw [Nat.floor_eq_iff bot_le, ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe]
  push_cast
  norm_num

/-- With two actions and the policy of weight $9/10$ for the first action, no node has cost at most
$1/2$, and at most one node has cost at most $1$. -/
example : {n : List (Fin 2) | levinCost nineTenths n ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞)}.ncard = 0 ∧
    {n : List (Fin 2) | levinCost nineTenths n ≤ ((1 : ℝ≥0) : ℝ≥0∞)}.ncard ≤ 1 := by
  have h1 := (levinCost_mono_and_ncard_le nineTenths nineTenths_sum (1 / 2)).2.2
  have h2 := (levinCost_mono_and_ncard_le nineTenths nineTenths_sum 1).2.2
  have hf : ⌊(1 / 2 : ℝ≥0)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero, ← NNReal.coe_lt_coe]
    push_cast
    norm_num
  rw [hf] at h1
  exact ⟨Nat.le_zero.1 h1, by simpa using h2⟩

end Cslib.Planning.LevinTreeSearch
