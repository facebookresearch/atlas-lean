/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.IndependentSetRigidity
import Mathlib.Tactic

/-! # Sharp and strict independent sets in the complete tripartite graph

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.5, Problem 4.2(1)–(2), p. 122. The chosen graph has three
parts of size two and four neighbors per vertex. Each full part attains the ratio bound;
a singleton is independent but not an equality case. -/

open Matrix Finset MathlibExt.Combinatorics.IndependentRigidity

private abbrev V := Fin 3 × Bool
private noncomputable def P : Matrix V V ℝ := fun i j ↦ if i.1 = j.1 then 0 else 1 / 4

private lemma tripartite_symm : P.IsSymm := by ext i j; simp [P, eq_comm]
private lemma stochastic : P ∈ doublyStochastic ℝ V := by
  have row (i : V) : ∑ j, P i j = 1 := by
    obtain ⟨a, b⟩ := i; fin_cases a <;> norm_num [P, Fintype.sum_prod_type, Fin.sum_univ_three]
  rw [mem_doublyStochastic_iff_sum]; refine ⟨fun i j ↦ ?_, row, fun j ↦ ?_⟩
  · unfold P; split <;> norm_num
  · simpa only [tripartite_symm.apply j] using row j

private lemma lower_half : Lower P (1 / 2) := by
  intro x hx
  let a (k : Fin 3) := x (k, true) + x (k, false)
  have sum0 : a 0 + a 1 + a 2 = 0 := by
    simpa [a, Fintype.sum_prod_type, Fin.sum_univ_three] using hx
  have act (i : V) : (P *ᵥ x) i = -(a i.1) / 4 := by
    obtain ⟨k, b⟩ := i; fin_cases k <;>
      simp [mulVec, dotProduct, P, a, Fintype.sum_prod_type, Fin.sum_univ_three] <;>
      dsimp [a] at sum0 <;> linarith only [sum0]
  have sqr (i : Fin 3) := sq_nonneg (x (i, true) - x (i, false))
  simp only [dotProduct, Fintype.sum_prod_type, act, Fintype.sum_bool, Fin.sum_univ_three, a]
  nlinarith only [sqr 0, sqr 1, sqr 2]

-- Every vertex has exactly half of its outgoing mass in each *other* part.
example (c : Fin 3) (i : V) :
    ∑ j ∈ univ.filter (fun j : V ↦ j.1 = c), P i j = if i.1 = c then 0 else 1 / 2 := by
  have h := coloring stochastic tripartite_symm (by norm_num : (0 : ℝ) ≤ 1 / 2) lower_half Prod.fst
    (fun i j e ↦ by simp [P, e])
  exact (h.2 (by norm_num) c).2 i

-- The singleton misses equality: the squared residual is 1/8, below the certified 3/8.
example : let u : V := (0, false)
    (∑ i : V, (P i u + (1 / 2) * (if i = u then 1 else 0) - 1 / 4) ^ 2) = 1 / 8 := by
  norm_num [P, Fintype.sum_prod_type, Fin.sum_univ_three]

example : let S : Finset V := {(0, false)}
    (∑ i, ((∑ j ∈ S, P i j) + (1 / 2) * (if i ∈ S then 1 else 0) - 1 / 4) ^ 2) ≤ 3 / 8 := by
  let S : Finset V := {(0, false)}
  have h := (ratio_stability stochastic tripartite_symm (by norm_num) lower_half S (by
    intro i hi j hj; simp only [S, mem_singleton] at hi hj; simp [hi, hj, P])).2
  norm_num [S, Fintype.card_prod] at h ⊢; exact h

-- At β = 0 there is no nonempty independent set; the loop on this one-state walk is retained.
example (S : Finset Unit) (hi : ∀ i ∈ S, ∀ j ∈ S, (1 : Matrix Unit Unit ℝ) i j = 0) : S = ∅ := by
  have hl : Lower (1 : Matrix Unit Unit ℝ) 0 := by
    intro x _; simp only [zero_mul, neg_zero, one_mulVec]
    exact sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have h := (ratio_stability (P := (1 : Matrix Unit Unit ℝ)) (doublyStochastic ℝ Unit).one_mem
    (by simp [Matrix.IsSymm]) le_rfl hl S hi).1
  simpa using h
