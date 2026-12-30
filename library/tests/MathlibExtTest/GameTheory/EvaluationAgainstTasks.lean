/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EvaluationAgainstTasks
import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Tests for evaluating agents against the hardest mixture of tasks

* Two agents and two tasks with the scores $(1, 0)$ and $(0, 1)$: the value is $1/2$ and the only
  evaluation is $(1/2, 1/2)$. With a second copy of the second task the set of evaluations is the
  same, while two copies of the second task give the mean scores $1/3$ and $2/3$.
* One task with the scores $2$ and $5$: the value is $5$, the largest score.
* One agent with the scores $3$, $1$ and $2$: every evaluation is $1$, its lowest score.
* A dominated agent with the scores $(1/4, 1/4)$ added to the first example: the value stays $1/2$,
  and the new agent has weight $0$ in every optimal law of the agent player.
* The example with the scores $(0, 0, 0)$ and $(-1, 1, -3)$: the evaluations $-1$ and $-3/2$ of the
  second agent against the uniform laws.
* The first item of the theorem on the meaning of the evaluations gives back one direction of the
  description of the optimal laws of the task player by their payoffs against single agents.
-/

open Matrix Convexity
open MathlibExt.GameTheory.ZeroSumOptimal MathlibExt.GameTheory.ZeroSumLP
open MathlibExt.GameTheory.EvaluationAgainstTasks

namespace MathlibExtTest.GameTheory.EvaluationAgainstTasks

/-- The identity scores of two agents on two tasks. -/
private def idScores : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]

/-- The uniform law on two points. -/
private noncomputable def half2 : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ by norm_num) (by simp)

private theorem half2_weights (j : Fin 2) : half2.weights j = 1 / 2 :=
  StdSimplex.ofWeights_weights _ _ _ j

/- The value of the identity scores is `1/2`. -/
private theorem value_idScores : matrixGameValue idScores = 1 / 2 := by
  refine (matrixGameValue_eq_of_certificate half2 half2 (fun j ↦ ?_) (fun i ↦ ?_)).1
  · fin_cases j <;> simp [idScores, Matrix.vecMul, dotProduct, Fin.sum_univ_two, half2_weights]
  · fin_cases i <;> simp [idScores, Matrix.mulVec, dotProduct, Fin.sum_univ_two, half2_weights]

-- With the scores `(1, 0)` and `(0, 1)` the value is `1/2` and the only evaluation is `(1/2, 1/2)`.
example : matrixGameValue idScores = 1 / 2 ∧ evaluations idScores = {fun _ ↦ 1 / 2} := by
  refine ⟨value_idScores, ?_⟩
  ext e
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [isMinimaxStrategy_iff (by norm_num) (by norm_num), value_idScores] at hq
    have h0 := hq 0
    have h1 := hq 1
    have hs := q.total_of_fintype
    simp only [idScores, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 hs
    norm_num at h0 h1
    funext i
    fin_cases i <;> simp [idScores, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  · rintro rfl
    refine ⟨half2, ?_, ?_⟩
    · rw [isMinimaxStrategy_iff (by norm_num) (by norm_num), value_idScores]
      intro i
      fin_cases i <;> simp [idScores, Matrix.mulVec, dotProduct, Fin.sum_univ_two, half2_weights]
    · funext i
      fin_cases i <;> simp [idScores, Matrix.mulVec, dotProduct, Fin.sum_univ_two, half2_weights]

-- A second copy of the second task changes neither the value nor the set of evaluations.
example : matrixGameValue (!![1, 0, 0; 0, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) = 1 / 2 ∧
    evaluations (!![1, 0, 0; 0, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) = evaluations idScores := by
  obtain ⟨hv, he⟩ := value_eq_and_evaluations_eq_of_mixed_task idScores
    (!![1, 0, 0; 0, 1, 1] : Matrix (Fin 2) (Fin 3) ℝ) (StdSimplex.single 1)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i ↦ by
      fin_cases i <;> simp [idScores, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        StdSimplex.single])
  exact ⟨hv.trans value_idScores, he⟩

-- With two copies of the second task the mean scores of the two agents are `1/3` and `2/3`.
example : (∑ j, ((![1, 2] : Fin 2 → ℕ) j : ℝ) * idScores 0 j) / ∑ j, ((![1, 2] : Fin 2 → ℕ) j : ℝ)
      = 1 / 3 ∧
    (∑ j, ((![1, 2] : Fin 2 → ℕ) j : ℝ) * idScores 1 j) / ∑ j, ((![1, 2] : Fin 2 → ℕ) j : ℝ)
      = 2 / 3 := by
  simp [idScores, Fin.sum_univ_two]
  norm_num

-- Copies of one task can rank either agent first.
example : (∃ k : Fin 2 → ℕ, (∀ j, 1 ≤ k j) ∧ (∀ j, j ≠ 0 → k j = 1) ∧
      (∑ j, (k j : ℝ) * idScores 1 j) / ∑ j, (k j : ℝ) <
        (∑ j, (k j : ℝ) * idScores 0 j) / ∑ j, (k j : ℝ)) ∧
    (∃ k : Fin 2 → ℕ, (∀ j, 1 ≤ k j) ∧ (∀ j, j ≠ 1 → k j = 1) ∧
      (∑ j, (k j : ℝ) * idScores 0 j) / ∑ j, (k j : ℝ) <
        (∑ j, (k j : ℝ) * idScores 1 j) / ∑ j, (k j : ℝ)) :=
  exists_copies_mean_lt idScores (a := 0) (b := 1) (j₁ := 0) (j₂ := 1)
    (by simp [idScores]) (by simp [idScores])

-- One task with the scores `2` and `5`: the value is `5`, the largest score.
example : matrixGameValue (!![2; 5] : Matrix (Fin 2) (Fin 1) ℝ) = 5 := by
  refine (matrixGameValue_eq_of_certificate (StdSimplex.single 1) (StdSimplex.single 0)
    (fun j ↦ ?_) (fun i ↦ ?_)).1
  · fin_cases j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, StdSimplex.single]
  · fin_cases i <;> simp [Matrix.mulVec, dotProduct, StdSimplex.single]
    norm_num

-- One agent: every evaluation of the agent is its lowest score `1`.
example (e : Fin 1 → ℝ) (he : e ∈ evaluations (!![3, 1, 2] : Matrix (Fin 1) (Fin 3) ℝ)) :
    e 0 = 1 := by
  have hv : matrixGameValue (!![3, 1, 2] : Matrix (Fin 1) (Fin 3) ℝ) = 1 := by
    refine (matrixGameValue_eq_of_certificate (StdSimplex.single 0) (StdSimplex.single 1)
      (fun j ↦ ?_) (fun i ↦ ?_)).1
    · fin_cases j <;> simp [Matrix.vecMul, dotProduct, StdSimplex.single]
    · fin_cases i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, StdSimplex.single]
  have hp : IsMaximinStrategy (!![3, 1, 2] : Matrix (Fin 1) (Fin 3) ℝ) (StdSimplex.single 0) := by
    rw [isMaximinStrategy_iff (by norm_num) (by norm_num), hv]
    intro j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, StdSimplex.single]
  rw [← hv]
  exact (evaluation_le_value _ he).2 _ hp 0 (by simp [StdSimplex.single])

/-- The identity scores with a third agent scoring `1/4` on both tasks. -/
private noncomputable def dominatedScores : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1/4, 1/4]

-- The value stays `1/2`, and the dominated agent has weight `0` in every optimal law of the agent
-- player, since its evaluation `1/4` is below the value `1/2`.
example : matrixGameValue dominatedScores = 1 / 2 ∧
    ∀ p : StdSimplex ℝ (Fin 3), IsMaximinStrategy dominatedScores p → p.weights 2 = 0 := by
  obtain ⟨hv, hiff, -⟩ := value_eq_and_evaluations_eq_of_dominated_agent idScores dominatedScores
    half2 (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun j ↦ by
      fin_cases j <;> simp [dominatedScores, idScores, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, half2_weights] <;> norm_num)
  rw [value_idScores] at hv
  refine ⟨hv, fun p hp ↦ ?_⟩
  have hq : IsMinimaxStrategy dominatedScores half2 := by
    rw [hiff, isMinimaxStrategy_iff (by norm_num) (by norm_num), value_idScores]
    intro i
    fin_cases i <;> simp [idScores, Matrix.mulVec, dotProduct, Fin.sum_univ_two, half2_weights]
  by_contra h
  have := (evaluation_le_value dominatedScores ⟨half2, hq, rfl⟩).2 p hp 2 h
  rw [hv] at this
  simp [dominatedScores, Matrix.mulVec, dotProduct, Fin.sum_univ_two, half2_weights] at this
  norm_num at this

-- The uniform laws give the second agent `-1` in the example and `-3/2` after the copy.
example : (∃ u : StdSimplex ℝ (Fin 3), (∀ j, u.weights j = 1 / 3) ∧
      (exampleScores *ᵥ u.weights) 1 = -1) ∧
    ∃ u : StdSimplex ℝ (Fin 4), (∀ j, u.weights j = 1 / 4) ∧
      (exampleScoresCopy *ᵥ u.weights) 1 = -3 / 2 := by
  obtain ⟨-, -, ⟨u, hu, -, -, h⟩, ⟨u', hu', -, -, h'⟩, -⟩ := uniform_evaluation_changes
  exact ⟨⟨u, hu, h⟩, u', hu', h'⟩

-- The first item of the theorem on the meaning of the evaluations gives back one direction of
-- the description of the optimal laws of the task player by their payoffs against single agents.
example {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (q : StdSimplex ℝ (Fin n))
    (hq : IsMinimaxStrategy S q) (i : Fin m) : (S *ᵥ q.weights) i ≤ matrixGameValue S :=
  (evaluation_le_value S ⟨q, hq, rfl⟩).1 i

end MathlibExtTest.GameTheory.EvaluationAgainstTasks
