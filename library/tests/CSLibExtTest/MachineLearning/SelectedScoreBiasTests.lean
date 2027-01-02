/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SelectedScoreBias
import Mathlib.Tactic

/-!
# The score of a selected candidate: tests

* A score right on average given the true value: `V = 0` and `S = ±1` with probability `1/2`.
  With two candidates the kept score has mean `1/2`, while the kept value is `0`.
* A calibrated score: three equally likely candidates with scores `0, 0, 1` and values `-1, 1, 1`.
  With two candidates the kept value and the kept score both have mean `5/9`.
* More candidates can hurt when the mean value decreases with the score: two equally likely
  candidates with scores `0, 1` and values `1, 0`; the kept value has mean `1/2` with one draw and
  `1/4` with two.
-/

namespace CSLibExtTest.MachineLearning.SelectedScoreBiasTests

open Finset Cslib.MachineLearning.SelectedScoreBias

-- The sum over two draws.
private theorem sum_two {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    ∑ ω, f ω = ∑ a, ∑ b, f ![a, b] := by
  rw [← Equiv.sum_comp (piFinTwoEquiv fun _ : Fin 2 ↦ α).symm, Fintype.sum_prod_type]
  rfl

-- The sum over one draw.
private theorem sum_one {α : Type*} [Fintype α] (f : (Fin 1 → α) → ℝ) :
    ∑ ω, f ω = ∑ a, f (fun _ ↦ a) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) α).symm]
  rfl

-- The kept score of two draws is the larger score.
private theorem score_pick_two {α : Type*} [Fintype α] (S : α → ℝ) (ω : Fin 2 → α) :
    S (pick S ω) = max (S (ω 0)) (S (ω 1)) := by
  rw [((sum_prod_mul_pick (n := 2) (fun _ ↦ (1 : ℝ)) S S).1 ω)]
  apply le_antisymm
  · exact sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp
  · exact max_le (le_sup' (fun i ↦ S (ω i)) (mem_univ 0)) (le_sup' (fun i ↦ S (ω i)) (mem_univ 1))

-- Two equally likely candidates.
private noncomputable def half : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-! ### A score right on average given the true value -/

-- The scores `-1, 1`.
private def pm : Fin 2 → ℝ := ![-1, 1]

example : ∑ ω : Fin 2 → Fin 2, (∏ i, half (ω i)) * pm (pick pm ω) = 1 / 2 := by
  simp only [score_pick_two]
  rw [sum_two]
  norm_num [half, pm, Fin.sum_univ_two, Fin.prod_univ_two]

example : ∑ ω : Fin 2 → Fin 2, (∏ i, half (ω i)) * (fun _ ↦ (0 : ℝ)) (pick pm ω) ≤
    ∑ ω : Fin 2 → Fin 2, (∏ i, half (ω i)) * pm (pick pm ω) :=
  (sum_prod_mul_pick half pm (fun _ ↦ 0)).2.2.2 (fun _ ↦ by norm_num [half])
    (fun v ↦ by
      rw [sum_filter]
      by_cases hv : (0 : ℝ) = v
      · subst hv
        norm_num [Fin.sum_univ_two, half, pm]
      · simp [hv])

/-! ### A calibrated score -/

-- Three equally likely candidates.
private noncomputable def third : Fin 3 → ℝ := fun _ ↦ 1 / 3

-- The scores `0, 0, 1`.
private def sc : Fin 3 → ℝ := ![0, 0, 1]

-- The values `-1, 1, 1`.
private def va : Fin 3 → ℝ := ![-1, 1, 1]

private theorem calibrated (s : ℝ) : ∑ x ∈ {x | sc x = s}, third x * (va x - s) = 0 := by
  rw [sum_filter]
  by_cases h0 : (0 : ℝ) = s
  · subst h0
    simp [Fin.sum_univ_three, sc, va, third]
  by_cases h1 : (1 : ℝ) = s
  · subst h1
    simp [Fin.sum_univ_three, sc, va, third]
  · simp [Fin.sum_univ_three, sc, h0, h1]

example : ∑ ω : Fin 2 → Fin 3, (∏ i, third (ω i)) * va (pick sc ω) = 5 / 9 := by
  rw [(sum_prod_mul_pick third sc va).2.2.1 calibrated]
  simp only [score_pick_two]
  rw [sum_two]
  norm_num [third, sc, Fin.sum_univ_three, Fin.prod_univ_two]

/-! ### More candidates can hurt -/

-- The scores `0, 1`.
private def zo : Fin 2 → ℝ := ![0, 1]

-- The values `1, 0`.
private def oz : Fin 2 → ℝ := ![1, 0]

private theorem oz_eq (x : Fin 2) : oz x = 1 - zo x := by
  fin_cases x <;> norm_num [oz, zo]

example : ∑ ω : Fin 1 → Fin 2, (∏ i, half (ω i)) * oz (pick zo ω) = 1 / 2 ∧
    ∑ ω : Fin 2 → Fin 2, (∏ i, half (ω i)) * oz (pick zo ω) = 1 / 4 := by
  simp only [oz_eq, score_pick_two]
  constructor
  · rw [sum_one]
    have h : ∀ a : Fin 2, pick zo (fun _ : Fin 1 ↦ a) = a := fun a ↦ rfl
    simp only [h]
    norm_num [half, zo, Fin.sum_univ_two]
  · rw [sum_two]
    norm_num [half, zo, Fin.sum_univ_two, Fin.prod_univ_two]

end CSLibExtTest.MachineLearning.SelectedScoreBiasTests
