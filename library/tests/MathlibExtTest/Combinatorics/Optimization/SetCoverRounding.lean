/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Optimization.SetCoverRounding
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Tests for optimal fractional set covers

The result of `MathlibExt.Combinatorics.Optimization.SetCoverRounding` on the cyclic family
$S_j = \{j, j + 1\}$ of subsets of `Fin 3`, in which every element lies in exactly two sets: with
unit weights the linear relaxation has optimal value $3/2$, attained by $x \equiv 1/2$.
-/

@[expose] public section

open MathlibExt.Combinatorics.Optimization.SetCoverRounding Finset

namespace MathlibExtTest.Combinatorics.Optimization.SetCoverRounding

/-- The cyclic family $S_j = \{j, j + 1\}$ of subsets of `Fin 3`. -/
def S : Fin 3 → Finset (Fin 3) := fun j => {j, j + 1}

theorem filter_S_zero : (univ.filter fun j => (0 : Fin 3) ∈ S j) = {0, 2} := by decide

theorem filter_S_one : (univ.filter fun j => (1 : Fin 3) ∈ S j) = {0, 1} := by decide

theorem filter_S_two : (univ.filter fun j => (2 : Fin 3) ∈ S j) = {1, 2} := by decide

theorem half_cover (e : Fin 3) : 1 ≤ ∑ j with e ∈ S j, (fun _ => (1 / 2 : ℝ)) j := by
  fin_cases e <;> simp [filter_S_zero, filter_S_one, filter_S_two]

/-- An optimal fractional cover for unit weights has weight exactly $3/2$: at most the weight
of $x \equiv 1/2$, and at least $3/2$ because each set is counted for two elements. -/
example : ∃ x : Fin 3 → ℝ, ((∀ j, 0 ≤ x j) ∧ ∀ e, 1 ≤ ∑ j with e ∈ S j, x j) ∧
    ∑ j, (1 : ℝ) * x j = 3 / 2 := by
  obtain ⟨x, ⟨hx0, hx⟩, hmin⟩ :=
    exists_isMinOn_fractionalCover S (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      fun e => ⟨e, by simp [S]⟩
  refine ⟨x, ⟨hx0, hx⟩, le_antisymm ?_ ?_⟩
  · have := hmin (fun _ => 1 / 2) (fun _ => by norm_num) half_cover
    simp only [Fin.sum_univ_three] at this ⊢
    linarith
  · have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    rw [filter_S_zero, sum_pair (by decide)] at h0
    rw [filter_S_one, sum_pair (by decide)] at h1
    rw [filter_S_two, sum_pair (by decide)] at h2
    simp only [Fin.sum_univ_three]
    linarith

end MathlibExtTest.Combinatorics.Optimization.SetCoverRounding
