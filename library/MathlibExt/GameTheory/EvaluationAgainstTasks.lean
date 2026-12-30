/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import MathlibExt.GameTheory.ZeroSumBestResponse
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Analysis.Convex.Jensen

/-!
# Evaluating agents against the hardest mixture of tasks

Agents are compared by their mean score over a set of tasks. Copies of a task, or tasks whose scores
are mixtures of the scores on old tasks, can change this ranking although nothing new is learned. Is
there an evaluation that does not change?

The mean score is the evaluation against the uniform law on the tasks. Here the law on the tasks is
one that is hardest for the best agent: in the zero-sum game in which an agent player chooses a law
$p$ on the agents, a task player chooses a law $q$ on the tasks and the agent player receives
$p^\top S q$, an optimal law $q$ of the task player gives the agents the evaluations $S q$.

* `evaluations`: the set $\mathcal E(S)$ of the vectors $S q$ over the optimal laws $q$ of the task
  player.
* `exists_copies_mean_lt`: if agent $a$ scores more than agent $b$ on task $j_1$ and less on task
  $j_2$, copies of $j_1$ alone make the mean score of $a$ strictly larger than that of $b$, and
  copies of $j_2$ alone make it strictly smaller.
* `value_eq_and_evaluations_eq_of_mixed_task`: a new task whose scores are the mixture $S c$ of the
  old tasks, for a law $c$ on the tasks, changes neither the value nor the set of evaluations.
* `value_eq_and_evaluations_eq_of_dominated_agent`: a new agent whose scores are at most the mixture
  $c^\top S$ of the old agents, for a law $c$ on the agents, changes neither the value, nor the
  optimal laws of the task player, nor the evaluations of the old agents.
* `evaluation_le_value`: every evaluation of an agent is at most the value $v$, and equals $v$ for
  every agent with nonzero weight in some optimal law of the agent player.
* `exampleScores`, `exampleScoresCopy`: the scores $(0, 0, 0)$ and $(-1, 1, -3)$ of two agents on
  three tasks, and the same scores with a second copy of the third task.
* `uniform_evaluation_changes`: in this example the uniform law is the only optimal law of largest
  entropy, and the evaluation it gives the second agent moves from $-1$ to $-3/2$ when the third
  task is copied, while the set of evaluations is the same.

**Reading.** For every real matrix of scores, the value and the set of evaluations do not change
when a task whose scores are a mixture of the scores on the old tasks, for instance a copy, is
added. They do not change either when an agent whose scores are at most a mixture of the scores of
the old agents is added, and the evaluations of the old agents stay the same. The mean score, in
contrast, can be moved either way by copies of one task as soon as two agents each score more than
the other on some task. A single choice of optimal law can still move inside the set of evaluations:
in the example the evaluation of the second agent against the optimal law of largest entropy moves
from $-1$ to $-3/2$ when the third task is copied. An agent whose evaluation against an optimal law
of the task player is below the value has weight $0$ in every optimal law of the agent player.

Not claimed: which evaluation in the set should be chosen, or how to compute an optimal law.

## References

* D. Balduzzi, K. Tuyls, J. Perolat and T. Graepel, *Re-evaluating evaluation*, Advances in Neural
  Information Processing Systems (NeurIPS), 2018.
* R. Savani and B. von Stengel, *Hard-to-Solve Bimatrix Games*, Econometrica 74 (2006), 397–429,
  Section 2, Lemma 1.
-/

@[expose] public section

open Matrix Convexity Finset
open MathlibExt.GameTheory.ZeroSumOptimal MathlibExt.GameTheory.ZeroSumLP

namespace MathlibExt.GameTheory.EvaluationAgainstTasks

/-- **The evaluations of the agents against the optimal laws of the task player.** Let $S$ be a real
$m \times n$ matrix, $S_{ij}$ the score of agent $i$ on task $j$. In the zero-sum game in which an
agent player chooses a law $p$ on the agents, a task player chooses a law $q$ on the tasks and the
agent player receives $p^\top S q$, a law $q$ is optimal for the task player when
$\sup_p p^\top S q = \inf_{q'} \sup_p p^\top S q'$, the suprema and infima running over all laws,
with the value $0$ for a supremum over no law. The set of evaluations is
$$\mathcal E(S) = \{ S q : q \text{ optimal for the task player} \},$$
a set of vectors indexed by the agents, with $(S q)_i = \sum_j S_{ij} q_j$.

Source: the evaluation of agents by their scores against an equilibrium of a game of agents against
tasks is, in substance, the Nash averaging of D. Balduzzi, K. Tuyls, J. Perolat and T. Graepel,
*Re-evaluating evaluation*, Advances in Neural Information Processing Systems (NeurIPS), 2018, which
uses the equilibrium of largest entropy; the set over all optimal laws is introduced here. -/
def evaluations {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) : Set (Fin m → ℝ) :=
  {e | ∃ q : StdSimplex ℝ (Fin n), IsMinimaxStrategy S q ∧ S *ᵥ q.weights = e}

/-! ### Helpers -/

-- A law exists only on a nonempty finite set.
private theorem pos_of_stdSimplex {k : ℕ} (w : StdSimplex ℝ (Fin k)) : 0 < k :=
  Fin.pos_iff_nonempty.2 w.nonempty

-- The payoff of a row law against a pure column.
private theorem payoff_single {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (p : StdSimplex ℝ (Fin m))
    (j : Fin n) : p.weights ⬝ᵥ (S *ᵥ (StdSimplex.single (R := ℝ) j).weights) =
      (p.weights ᵥ* S) j := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm,
    MathlibExt.GameTheory.ZeroSumBestResponse.single_weights_dotProduct]

-- Both players have laws that certify the value.
private theorem exists_certificate {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (S : Matrix (Fin m) (Fin n) ℝ) :
    ∃ p : StdSimplex ℝ (Fin m), ∃ q : StdSimplex ℝ (Fin n),
      (∀ j, matrixGameValue S ≤ (p.weights ᵥ* S) j) ∧
        ∀ i, (S *ᵥ q.weights) i ≤ matrixGameValue S := by
  obtain ⟨p, q, hp, hq⟩ := matrixGame_exists_isSaddlePointOn hm hn S
  have h1 : ∀ j, p.weights ⬝ᵥ (S *ᵥ q.weights) ≤ (p.weights ᵥ* S) j := fun j ↦ by
    have := hq (StdSimplex.single j)
    rwa [payoff_single] at this
  have h2 : ∀ i, (S *ᵥ q.weights) i ≤ p.weights ⬝ᵥ (S *ᵥ q.weights) := fun i ↦ by
    have := hp (StdSimplex.single i)
    rwa [MathlibExt.GameTheory.ZeroSumBestResponse.single_weights_dotProduct] at this
  obtain ⟨hv, -, -⟩ := matrixGameValue_eq_of_certificate p q h1 h2
  exact ⟨p, q, by rw [hv]; exact h1, by rw [hv]; exact h2⟩

-- A law extended by a zero weight at the end.
private noncomputable def extendZero {k : ℕ} (w : StdSimplex ℝ (Fin k)) :
    StdSimplex ℝ (Fin (k + 1)) :=
  StdSimplex.ofWeights (Fin.snoc (fun j ↦ w.weights j) 0)
    (fun j ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simp
      · simp)
    (by simp [Fin.sum_univ_castSucc, w.total_of_fintype])

-- The weights of the extended law.
private theorem extendZero_castSucc {k : ℕ} (w : StdSimplex ℝ (Fin k)) (j : Fin k) :
    (extendZero w).weights (Fin.castSucc j) = w.weights j := by
  simp [extendZero]

-- The last weight of the extended law is zero.
private theorem extendZero_last {k : ℕ} (w : StdSimplex ℝ (Fin k)) :
    (extendZero w).weights (Fin.last k) = 0 := by
  simp [extendZero]

-- There is no law on an empty set.
private theorem isEmpty_stdSimplex_zero : IsEmpty (StdSimplex ℝ (Fin 0)) :=
  ⟨fun w ↦ lt_irrefl 0 (pos_of_stdSimplex w)⟩

-- Without agents the value is `0`.
private theorem matrixGameValue_of_zero_rows {n : ℕ} (S : Matrix (Fin 0) (Fin n) ℝ) :
    matrixGameValue S = 0 := by
  have := isEmpty_stdSimplex_zero
  simp [matrixGameValue]

-- Without agents every law on tasks is optimal, so every vector is an evaluation.
private theorem evaluations_of_zero_rows {n : ℕ} (hn : 0 < n) (S : Matrix (Fin 0) (Fin n) ℝ) :
    evaluations S = Set.univ := by
  have := isEmpty_stdSimplex_zero
  have : Nonempty (StdSimplex ℝ (Fin n)) := ⟨StdSimplex.single ⟨0, hn⟩⟩
  ext e
  simp only [Set.mem_univ, iff_true]
  obtain ⟨q⟩ := this
  refine ⟨q, ?_, Subsingleton.elim _ _⟩
  simp [IsMinimaxStrategy]

-- Without tasks the value is `0`.
private theorem matrixGameValue_of_zero_cols {m : ℕ} (hm : 0 < m) (S : Matrix (Fin m) (Fin 0) ℝ) :
    matrixGameValue S = 0 := by
  have := isEmpty_stdSimplex_zero
  have : Nonempty (StdSimplex ℝ (Fin m)) := ⟨StdSimplex.single ⟨0, hm⟩⟩
  simp [matrixGameValue]

/-! ### The mean score follows the copies -/

-- Copies of a task on which `a` beats `b` make the mean score of `a` larger.
private theorem exists_copies_aux {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) {a b : Fin m}
    {j₁ : Fin n} (h₁ : S b j₁ < S a j₁) :
    ∃ k : Fin n → ℕ, (∀ j, 1 ≤ k j) ∧ (∀ j, j ≠ j₁ → k j = 1) ∧
      (∑ j, (k j : ℝ) * S b j) / ∑ j, (k j : ℝ) <
        (∑ j, (k j : ℝ) * S a j) / ∑ j, (k j : ℝ) := by
  classical
  have hd0 : 0 < S a j₁ - S b j₁ := sub_pos.2 h₁
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ j, (S b j - S a j)) / (S a j₁ - S b j₁))
  refine ⟨fun j ↦ 1 + if j = j₁ then N else 0, fun j ↦ by simp, fun j hj ↦ by simp [hj], ?_⟩
  have hK : 0 < ∑ j, (((1 + if j = j₁ then N else 0 : ℕ)) : ℝ) :=
    Finset.sum_pos (fun j _ ↦ by positivity) ⟨j₁, Finset.mem_univ _⟩
  refine div_lt_div_of_pos_right ?_ hK
  have key : ∀ x : Fin n → ℝ, ∑ j, (((1 + if j = j₁ then N else 0 : ℕ)) : ℝ) * x j =
      ∑ j, x j + N * x j₁ := by
    intro x
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ite, Nat.cast_zero, add_mul, one_mul,
      ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [key, key]
  have h := (div_lt_iff₀ hd0).1 hN
  rw [Finset.sum_sub_distrib, mul_sub] at h
  linarith

/-- **If agent $a$ scores more than agent $b$ on task $j_1$ and less on task $j_2$, copies of task
$j_1$ alone make the mean score of $a$ strictly larger than that of $b$, and copies of task $j_2$
alone make it strictly smaller.** Let $S$ be a real $m \times n$ matrix, $S_{ij}$ the score of agent
$i$ on task $j$, and let $a, b$ be agents and $j_1, j_2$ tasks with $S_{b j_1} < S_{a j_1}$ and
$S_{a j_2} < S_{b j_2}$. For numbers of copies $k_j \ge 1$ of the tasks, the mean score of agent $i$
is $\sum_j k_j S_{ij} / \sum_j k_j$. Then

1. there are numbers $k_j \ge 1$ with $k_j = 1$ for every $j \ne j_1$ for which the mean score of
   $b$ is strictly smaller than that of $a$;
2. there are numbers $k_j \ge 1$ with $k_j = 1$ for every $j \ne j_2$ for which the mean score of
   $a$ is strictly smaller than that of $b$.

Source: derived here. -/
theorem exists_copies_mean_lt {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) {a b : Fin m}
    {j₁ j₂ : Fin n} (h₁ : S b j₁ < S a j₁) (h₂ : S a j₂ < S b j₂) :
    (∃ k : Fin n → ℕ, (∀ j, 1 ≤ k j) ∧ (∀ j, j ≠ j₁ → k j = 1) ∧
      (∑ j, (k j : ℝ) * S b j) / ∑ j, (k j : ℝ) < (∑ j, (k j : ℝ) * S a j) / ∑ j, (k j : ℝ)) ∧
    (∃ k : Fin n → ℕ, (∀ j, 1 ≤ k j) ∧ (∀ j, j ≠ j₂ → k j = 1) ∧
      (∑ j, (k j : ℝ) * S a j) / ∑ j, (k j : ℝ) < (∑ j, (k j : ℝ) * S b j) / ∑ j, (k j : ℝ)) :=
  ⟨exists_copies_aux S h₁, exists_copies_aux S h₂⟩

/-! ### Redundant tasks and agents -/

/-- **A new task whose scores are a mixture of the scores on the old tasks changes neither the value
nor the set of evaluations.** Let $S$ be a real $m \times n$ matrix, $S_{ij}$ the score of agent $i$
on task $j$, let $c$ be a law on the $n$ tasks, and let $S'$ be the $m \times (n + 1)$ matrix whose
first $n$ columns are those of $S$ and whose last column is $S c$, with
$(S c)_i = \sum_j S_{ij} c_j$; a law $c$ concentrated on one task makes this column a copy of that
task. In the zero-sum game in which an agent player chooses a law $p$ on the agents, a task player
chooses a law $q$ on the tasks and the agent player receives $p^\top S q$, let $v(S)$ be the value
$\sup_p \inf_q p^\top S q$, which is $0$ when there is no agent, and let
$\mathcal E(S) = \{S q : q \text{ optimal for the task player}\}$, where $q$ is optimal when
$\sup_p p^\top S q = \inf_{q'} \sup_p p^\top S q'$. Then $v(S') = v(S)$ and
$\mathcal E(S') = \mathcal E(S)$.

Source: robustness of the evaluation to redundant copies of tasks and agents is the subject of D.
Balduzzi, K. Tuyls, J. Perolat and T. Graepel, *Re-evaluating evaluation*, Advances in Neural
Information Processing Systems (NeurIPS), 2018, who propose Nash averaging for it. Derived here: the
statement for the value and the set of evaluations of all optimal laws, for a task whose scores are
a mixture, with its proof. -/
theorem value_eq_and_evaluations_eq_of_mixed_task {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (S' : Matrix (Fin m) (Fin (n + 1)) ℝ) (c : StdSimplex ℝ (Fin n))
    (hold : ∀ i j, S' i (Fin.castSucc j) = S i j)
    (hnew : ∀ i, S' i (Fin.last n) = (S *ᵥ c.weights) i) :
    matrixGameValue S' = matrixGameValue S ∧ evaluations S' = evaluations S := by
  have hn := pos_of_stdSimplex c
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨by rw [matrixGameValue_of_zero_rows, matrixGameValue_of_zero_rows],
      by rw [evaluations_of_zero_rows (Nat.succ_pos n), evaluations_of_zero_rows hn]⟩
  have hext : ∀ q : StdSimplex ℝ (Fin n), S' *ᵥ (extendZero q).weights = S *ᵥ q.weights :=
    fun q ↦ by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, extendZero_castSucc,
        extendZero_last, hold, mul_zero, add_zero]
  obtain ⟨p, q, hp, hq⟩ := exists_certificate hm hn S
  have hp' : ∀ j, matrixGameValue S ≤ (p.weights ᵥ* S') j := by
    intro j
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · have h : (p.weights ᵥ* S') (Fin.last n) = ∑ j, c.weights j * (p.weights ᵥ* S) j := by
        simp only [Matrix.vecMul, dotProduct, hnew, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [h]
      calc matrixGameValue S = ∑ j, c.weights j * matrixGameValue S := by
            rw [← Finset.sum_mul, c.total_of_fintype, one_mul]
        _ ≤ ∑ j, c.weights j * (p.weights ᵥ* S) j := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hp j) (StdSimplex.weights_nonneg j)
    · have h : (p.weights ᵥ* S') (Fin.castSucc j) = (p.weights ᵥ* S) j := by
        simp only [Matrix.vecMul, dotProduct, hold]
      rw [h]
      exact hp j
  have hq' : ∀ i, (S' *ᵥ (extendZero q).weights) i ≤ matrixGameValue S := by
    rw [hext]; exact hq
  obtain ⟨hv, -, -⟩ := matrixGameValue_eq_of_certificate p (extendZero q) hp' hq'
  refine ⟨hv, ?_⟩
  ext e
  constructor
  · rintro ⟨q'', hq'', rfl⟩
    have hle := (isMinimaxStrategy_iff hm (Nat.succ_pos n) S' q'').1 hq''
    rw [hv] at hle
    have htot := q''.total_of_fintype
    rw [Fin.sum_univ_castSucc] at htot
    have hw0 : ∀ j, 0 ≤ q''.weights (Fin.castSucc j) + q''.weights (Fin.last n) * c.weights j :=
      fun j ↦ add_nonneg (StdSimplex.weights_nonneg _)
        (mul_nonneg (StdSimplex.weights_nonneg _) (StdSimplex.weights_nonneg _))
    have hw1 : ∑ j, (q''.weights (Fin.castSucc j) + q''.weights (Fin.last n) * c.weights j) =
        1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, c.total_of_fintype, mul_one, htot]
    have hfold : S *ᵥ (StdSimplex.ofWeights _ hw0 hw1).weights = S' *ᵥ q''.weights := by
      ext i
      simp only [Matrix.mulVec, dotProduct, StdSimplex.ofWeights_weights, Fin.sum_univ_castSucc,
        hold, hnew, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    exact ⟨_, (isMinimaxStrategy_iff hm hn S _).2 fun i ↦ by rw [hfold]; exact hle i, hfold⟩
  · rintro ⟨q₀, hq₀, rfl⟩
    have hle := (isMinimaxStrategy_iff hm hn S q₀).1 hq₀
    exact ⟨extendZero q₀, (isMinimaxStrategy_iff hm (Nat.succ_pos n) S' _).2 fun i ↦ by
      rw [hv, hext]; exact hle i, hext q₀⟩

/-- **A new agent whose scores are at most a mixture of the scores of the old agents changes neither
the value, nor the optimal laws of the task player, nor the evaluations of the old agents.** Let $S$
be a real $m \times n$ matrix, $S_{ij}$ the score of agent $i$ on task $j$, let $c$ be a law on the
$m$ agents, and let $S'$ be the $(m + 1) \times n$ matrix whose first $m$ rows are those of $S$ and
whose last row $r$ satisfies $r_j \le \sum_i c_i S_{ij}$ for every task $j$. In the zero-sum game in
which an agent player chooses a law $p$ on the agents, a task player chooses a law $q$ on the tasks
and the agent player receives $p^\top S q$, let $v(S)$ be the value $\sup_p \inf_q p^\top S q$, call
$q$ optimal for the task player when $\sup_p p^\top S q = \inf_{q'} \sup_p p^\top S q'$, and let
$\mathcal E(S) = \{S q : q \text{ optimal}\}$. Then

1. $v(S') = v(S)$;
2. a law $q$ on the tasks is optimal for $S'$ if and only if it is optimal for $S$;
3. the vectors $((S' q)_1, \dots, (S' q)_m)$ of the first $m$ agents, over the laws $q$ optimal for
   $S'$, form the set $\mathcal E(S)$.

Source: robustness of the evaluation to redundant copies of agents and tasks is the subject of D.
Balduzzi, K. Tuyls, J. Perolat and T. Graepel, *Re-evaluating evaluation*, Advances in Neural
Information Processing Systems (NeurIPS), 2018, who propose Nash averaging for it. Derived here:
this statement, for an agent whose scores are at most a mixture, with its proof. -/
theorem value_eq_and_evaluations_eq_of_dominated_agent {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (S' : Matrix (Fin (m + 1)) (Fin n) ℝ) (c : StdSimplex ℝ (Fin m))
    (hold : ∀ i j, S' (Fin.castSucc i) j = S i j)
    (hnew : ∀ j, S' (Fin.last m) j ≤ (c.weights ᵥ* S) j) :
    matrixGameValue S' = matrixGameValue S ∧
    (∀ q : StdSimplex ℝ (Fin n), IsMinimaxStrategy S' q ↔ IsMinimaxStrategy S q) ∧
    (fun e ↦ e ∘ Fin.castSucc) '' evaluations S' = evaluations S := by
  have hm := pos_of_stdSimplex c
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have := isEmpty_stdSimplex_zero
    refine ⟨by rw [matrixGameValue_of_zero_cols (Nat.succ_pos m),
      matrixGameValue_of_zero_cols hm], fun q ↦ isEmptyElim q, ?_⟩
    have h1 : evaluations S' = ∅ := Set.eq_empty_of_forall_notMem fun e ⟨q, _⟩ ↦ isEmptyElim q
    have h2 : evaluations S = ∅ := Set.eq_empty_of_forall_notMem fun e ⟨q, _⟩ ↦ isEmptyElim q
    rw [h1, h2, Set.image_empty]
  have hS'q : ∀ q : StdSimplex ℝ (Fin n), ∀ i,
      (S' *ᵥ q.weights) (Fin.castSucc i) = (S *ᵥ q.weights) i := by
    intro q i; simp only [Matrix.mulVec, dotProduct, hold]
  have hlast : ∀ q : StdSimplex ℝ (Fin n), ∀ t : ℝ, (∀ i, (S *ᵥ q.weights) i ≤ t) →
      (S' *ᵥ q.weights) (Fin.last m) ≤ t := by
    intro q t h
    calc (S' *ᵥ q.weights) (Fin.last m) = ∑ j, S' (Fin.last m) j * q.weights j := rfl
      _ ≤ ∑ j, (c.weights ᵥ* S) j * q.weights j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hnew j) (StdSimplex.weights_nonneg j)
      _ = ∑ i, c.weights i * (S *ᵥ q.weights) i :=
          (Matrix.dotProduct_mulVec (⇑c.weights) S (⇑q.weights)).symm
      _ ≤ ∑ i, c.weights i * t := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (h i) (StdSimplex.weights_nonneg i)
      _ = t := by rw [← Finset.sum_mul, c.total_of_fintype, one_mul]
  obtain ⟨p, q, hp, hq⟩ := exists_certificate hm hn S
  have hp' : ∀ j, matrixGameValue S ≤ ((extendZero p).weights ᵥ* S') j := by
    intro j
    have h : ((extendZero p).weights ᵥ* S') j = (p.weights ᵥ* S) j := by
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, extendZero_castSucc,
        extendZero_last, hold, zero_mul, add_zero]
    rw [h]
    exact hp j
  have hq' : ∀ i, (S' *ᵥ q.weights) i ≤ matrixGameValue S := by
    intro i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · exact hlast q _ hq
    · rw [hS'q]; exact hq i
  obtain ⟨hv, -, -⟩ := matrixGameValue_eq_of_certificate (extendZero p) q hp' hq'
  have hiff : ∀ q : StdSimplex ℝ (Fin n), IsMinimaxStrategy S' q ↔ IsMinimaxStrategy S q := by
    intro q
    rw [isMinimaxStrategy_iff (Nat.succ_pos m) hn, isMinimaxStrategy_iff hm hn, hv]
    constructor
    · intro h i
      rw [← hS'q]
      exact h _
    · intro h i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · exact hlast q _ h
      · rw [hS'q]; exact h i
  refine ⟨hv, hiff, ?_⟩
  ext e
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, (hiff q).1 hq, funext fun i ↦ (hS'q q i).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨S' *ᵥ q.weights, ⟨q, (hiff q).2 hq, rfl⟩, funext fun i ↦ hS'q q i⟩

/-! ### What the evaluation means -/

/-- **Every evaluation of an agent is at most the value, with equality for every agent that has
nonzero weight in some optimal law of the agent player.** Let $S$ be a real $m \times n$ matrix,
$S_{ij}$ the score of agent $i$ on task $j$. In the zero-sum game in which an agent player chooses a
law $p$ on the agents, a task player chooses a law $q$ on the tasks and the agent player receives
$p^\top S q$, let $v$ be the value $\sup_p \inf_q p^\top S q$, call $q$ optimal for the task player
when $\sup_p p^\top S q = \inf_{q'} \sup_p p^\top S q'$, and call $p$ optimal for the agent player
when $\inf_q p^\top S q = \sup_{p'} \inf_q p'^\top S q$. Let $q$ be optimal for the task player and
$e = S q$. Then

1. $e_i \le v$ for every agent $i$;
2. $e_i = v$ for every agent $i$ with $p_i \ne 0$ for some law $p$ optimal for the agent player.

So an agent with $e_i < v$ has weight $0$ in every optimal law of the agent player.

Source: item 2 is a case of the support characterization of best responses, R. Savani and B. von
Stengel, *Hard-to-Solve Bimatrix Games*, Econometrica 74 (2006), 397–429, Section 2, Lemma 1,
attributed there to Nash (1951). Item 1 restates, for the evaluations, one direction of the
description of the optimal laws of the task player by their payoffs against single agents. -/
theorem evaluation_le_value {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) {e : Fin m → ℝ}
    (he : e ∈ evaluations S) :
    (∀ i, e i ≤ matrixGameValue S) ∧
    ∀ p : StdSimplex ℝ (Fin m), IsMaximinStrategy S p → ∀ i, p.weights i ≠ 0 →
      e i = matrixGameValue S := by
  obtain ⟨q, hq, rfl⟩ := he
  have hn := pos_of_stdSimplex q
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨fun i ↦ i.elim0, fun _ _ i ↦ i.elim0⟩
  have hle := (isMinimaxStrategy_iff hm hn S q).1 hq
  refine ⟨hle, fun p hp i hi ↦ ?_⟩
  have hge := (isMaximinStrategy_iff hm hn S p).1 hp
  have h1 : matrixGameValue S ≤ p.weights ⬝ᵥ (S *ᵥ q.weights) := by
    rw [Matrix.dotProduct_mulVec]
    calc matrixGameValue S = ∑ j, q.weights j * matrixGameValue S := by
          rw [← Finset.sum_mul, q.total_of_fintype, one_mul]
      _ ≤ ∑ j, (p.weights ᵥ* S) j * q.weights j := Finset.sum_le_sum fun j _ ↦ by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hge j) (StdSimplex.weights_nonneg j)
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ p.weights i * (matrixGameValue S - (S *ᵥ q.weights) i) :=
    fun i _ ↦ mul_nonneg (StdSimplex.weights_nonneg i) (sub_nonneg.2 (hle i))
  have hsum : ∑ i, p.weights i * (matrixGameValue S - (S *ᵥ q.weights) i) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg hnn)
    have h : ∑ i, p.weights i * (matrixGameValue S - (S *ᵥ q.weights) i) =
        matrixGameValue S - p.weights ⬝ᵥ (S *ᵥ q.weights) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.total_of_fintype, one_mul,
        dotProduct]
    rw [h]
    linarith
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_univ _)
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h hi
  · linarith

/-! ### The choice among the optimal laws matters -/

/-- **Scores of two agents on three tasks.** The $2 \times 3$ matrix with rows $(0, 0, 0)$ and
$(-1, 1, -3)$: the first agent scores $0$ on every task, and the second scores $-1$, $1$ and $-3$ on
the three tasks.

Source: introduced here as an example. -/
def exampleScores : Matrix (Fin 2) (Fin 3) ℝ := !![0, 0, 0; -1, 1, -3]

/-- **Scores of two agents on the three tasks with a second copy of the third task.** The
$2 \times 4$ matrix with rows $(0, 0, 0, 0)$ and $(-1, 1, -3, -3)$.

Source: introduced here as an example. -/
def exampleScoresCopy : Matrix (Fin 2) (Fin 4) ℝ := !![0, 0, 0, 0; -1, 1, -3, -3]

-- The uniform law on a finite set has strictly larger entropy than every other law.
private theorem sum_negMulLog_lt_of_ne_uniform {k : ℕ} (u q : StdSimplex ℝ (Fin k))
    (hu : ∀ j, u.weights j = 1 / k) (hq : q ≠ u) :
    ∑ j, Real.negMulLog (q.weights j) < ∑ j, Real.negMulLog (u.weights j) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (pos_of_stdSimplex u)
  have hne : ∃ j ∈ (univ : Finset (Fin k)), ∃ j' ∈ (univ : Finset (Fin k)),
      q.weights j ≠ q.weights j' := by
    by_contra h
    push Not at h
    apply hq
    have hall : ∀ j, q.weights j = 1 / k := by
      intro j
      have hsum := q.total_of_fintype
      have hc : ∑ j' : Fin k, q.weights j' = k * q.weights j := by
        rw [Finset.sum_congr rfl fun j' _ ↦ h j' (mem_univ _) j (mem_univ _)]
        simp
      rw [hc] at hsum
      field_simp
      linarith
    exact StdSimplex.weights_inj.1 (Finsupp.ext fun j ↦ by rw [hall j, hu j])
  have hJ := Real.strictConcaveOn_negMulLog.lt_map_sum (t := univ) (w := fun _ ↦ (1 : ℝ) / k)
    (p := fun j ↦ q.weights j) (fun _ _ ↦ by positivity) (by simp; field_simp)
    (fun j _ ↦ Set.mem_Ici.2 (StdSimplex.weights_nonneg j)) hne
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum, q.total_of_fintype, mul_one] at hJ
  simp only [hu, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := mul_lt_mul_of_pos_left hJ hk'
  rwa [← mul_assoc, mul_one_div_cancel hk'.ne', one_mul] at h

/-- **For the scores $(0, 0, 0)$ and $(-1, 1, -3)$ of two agents on three tasks, the only optimal
law of largest entropy is the uniform one and gives the second agent the evaluation $-1$; after a
second copy of the third task it gives $-3/2$, while the set of evaluations is the same.** Let $S$
be the matrix with rows $(0, 0, 0)$ and $(-1, 1, -3)$ and $S'$ the matrix with rows $(0, 0, 0, 0)$
and $(-1, 1, -3, -3)$. In the zero-sum game in which an agent player chooses a law $p$ on the
agents, a task player chooses a law $q$ on the tasks and the agent player receives $p^\top S q$,
call $q$ optimal for the task player when $\sup_p p^\top S q = \inf_{q'} \sup_p p^\top S q'$, and
let $H(q) = -\sum_j q_j \log q_j$, with $0 \log 0 = 0$, be the entropy of a law $q$. Then

1. the value $\sup_p \inf_q p^\top S q$ of $S$ is $0$;
2. a law $q = (q_1, q_2, q_3)$ is optimal for $S$ if and only if $-q_1 + q_2 - 3 q_3 \le 0$;
3. the uniform law $u$ on the three tasks is optimal for $S$, every other law $q$ has $H(q) < H(u)$,
   and $(S u)_2 = -1$;
4. the uniform law $u'$ on the tasks of $S'$ is optimal for $S'$, every other law $q'$ has
   $H(q') < H(u')$, and $(S' u')_2 = -3/2$;
5. the set $\{S q : q \text{ optimal for } S\}$ equals the set
   $\{S' q' : q' \text{ optimal for } S'\}$.

So in both games the only optimal law of largest entropy is the uniform one. The set of evaluations
is the same, while the evaluation of the second agent against this law moves from $-1$ to $-3/2$
when the third task is copied.

Source: derived here. -/
theorem uniform_evaluation_changes :
    matrixGameValue exampleScores = 0 ∧
    (∀ q : StdSimplex ℝ (Fin 3), IsMinimaxStrategy exampleScores q ↔
      -q.weights 0 + q.weights 1 - 3 * q.weights 2 ≤ 0) ∧
    (∃ u : StdSimplex ℝ (Fin 3), (∀ j, u.weights j = 1 / 3) ∧ IsMinimaxStrategy exampleScores u ∧
      (∀ q : StdSimplex ℝ (Fin 3), q ≠ u →
        ∑ j, Real.negMulLog (q.weights j) < ∑ j, Real.negMulLog (u.weights j)) ∧
      (exampleScores *ᵥ u.weights) 1 = -1) ∧
    (∃ u : StdSimplex ℝ (Fin 4), (∀ j, u.weights j = 1 / 4) ∧
      IsMinimaxStrategy exampleScoresCopy u ∧
      (∀ q : StdSimplex ℝ (Fin 4), q ≠ u →
        ∑ j, Real.negMulLog (q.weights j) < ∑ j, Real.negMulLog (u.weights j)) ∧
      (exampleScoresCopy *ᵥ u.weights) 1 = -3 / 2) ∧
    evaluations exampleScoresCopy = evaluations exampleScores := by
  have hrow0 : ∀ q : StdSimplex ℝ (Fin 3), (exampleScores *ᵥ q.weights) 0 = 0 := fun q ↦ by
    simp [exampleScores, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrow1 : ∀ q : StdSimplex ℝ (Fin 3),
      (exampleScores *ᵥ q.weights) 1 = -q.weights 0 + q.weights 1 - 3 * q.weights 2 := fun q ↦ by
    simp [exampleScores, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hrow0' : ∀ q : StdSimplex ℝ (Fin 4), (exampleScoresCopy *ᵥ q.weights) 0 = 0 := fun q ↦ by
    simp [exampleScoresCopy, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hrow1' : ∀ q : StdSimplex ℝ (Fin 4), (exampleScoresCopy *ᵥ q.weights) 1 =
      -q.weights 0 + q.weights 1 - 3 * q.weights 2 - 3 * q.weights 3 := fun q ↦ by
    simp [exampleScoresCopy, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have hv : matrixGameValue exampleScores = 0 := by
    refine (matrixGameValue_eq_of_certificate (StdSimplex.single 0) (StdSimplex.single 0)
      (fun j ↦ ?_) (fun i ↦ ?_)).1
    · fin_cases j <;> simp [exampleScores, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        StdSimplex.single]
    · fin_cases i
      · exact (hrow0 _).le
      · exact (hrow1 _).trans_le (by simp [StdSimplex.single])
  have hv' : matrixGameValue exampleScoresCopy = 0 := by
    refine (matrixGameValue_eq_of_certificate (StdSimplex.single 0) (StdSimplex.single 0)
      (fun j ↦ ?_) (fun i ↦ ?_)).1
    · fin_cases j <;> simp [exampleScoresCopy, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        StdSimplex.single]
    · fin_cases i
      · exact (hrow0' _).le
      · exact (hrow1' _).trans_le (by simp [StdSimplex.single])
  have hopt : ∀ q : StdSimplex ℝ (Fin 3), IsMinimaxStrategy exampleScores q ↔
      -q.weights 0 + q.weights 1 - 3 * q.weights 2 ≤ 0 := fun q ↦ by
    rw [isMinimaxStrategy_iff (by norm_num) (by norm_num), hv, Fin.forall_fin_two, hrow0, hrow1]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_rfl, h⟩⟩
  have hopt' : ∀ q : StdSimplex ℝ (Fin 4), IsMinimaxStrategy exampleScoresCopy q ↔
      -q.weights 0 + q.weights 1 - 3 * q.weights 2 - 3 * q.weights 3 ≤ 0 := fun q ↦ by
    rw [isMinimaxStrategy_iff (by norm_num) (by norm_num), hv', Fin.forall_fin_two, hrow0',
      hrow1']
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_rfl, h⟩⟩
  obtain ⟨u3, hu3w⟩ : ∃ u : StdSimplex ℝ (Fin 3), ∀ j, u.weights j = 1 / 3 :=
    ⟨StdSimplex.ofWeights (fun _ ↦ (1 : ℝ) / 3) (fun _ ↦ by norm_num) (by simp),
      fun j ↦ StdSimplex.ofWeights_weights _ _ _ j⟩
  obtain ⟨u4, hu4w⟩ : ∃ u : StdSimplex ℝ (Fin 4), ∀ j, u.weights j = 1 / 4 :=
    ⟨StdSimplex.ofWeights (fun _ ↦ (1 : ℝ) / 4) (fun _ ↦ by norm_num) (by simp),
      fun j ↦ StdSimplex.ofWeights_weights _ _ _ j⟩
  have hold : ∀ i j, exampleScoresCopy i (Fin.castSucc j) = exampleScores i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hnew : ∀ i, exampleScoresCopy i (Fin.last 3) =
      (exampleScores *ᵥ (StdSimplex.single (R := ℝ) (2 : Fin 3)).weights) i := by
    intro i
    fin_cases i <;> simp [exampleScores, exampleScoresCopy, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, StdSimplex.single]
  refine ⟨hv, hopt, ⟨u3, hu3w, (hopt u3).2 ?_, fun q hq ↦
    sum_negMulLog_lt_of_ne_uniform u3 q (by simpa using hu3w) hq, ?_⟩,
    ⟨u4, hu4w, (hopt' u4).2 ?_, fun q hq ↦
    sum_negMulLog_lt_of_ne_uniform u4 q (by simpa using hu4w) hq, ?_⟩,
    (value_eq_and_evaluations_eq_of_mixed_task exampleScores exampleScoresCopy _ hold hnew).2⟩
  · rw [hu3w, hu3w, hu3w]; norm_num
  · rw [hrow1, hu3w, hu3w, hu3w]; norm_num
  · rw [hu4w, hu4w, hu4w, hu4w]; norm_num
  · rw [hrow1', hu4w, hu4w, hu4w, hu4w]; norm_num

end MathlibExt.GameTheory.EvaluationAgainstTasks
