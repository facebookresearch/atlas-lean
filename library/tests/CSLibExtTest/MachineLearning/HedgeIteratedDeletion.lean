/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.HedgeIteratedDeletion
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.GameTheory.FiniteRationalizability
import Mathlib.Tactic

/-! # Tests for Hedge dynamics and iterated strict dominance

Two players have three actions each. The row player receives the payoffs
$\begin{pmatrix} 2 & 2 & 0 \\ 1 & 1 & 3 \\ -1 & -1 & -1 \end{pmatrix}$ and the column player
$\begin{pmatrix} 3 & 0 & 1 \\ 0 & 3 & 1 \\ 2 & 2 & 1 \end{pmatrix}$ (rows of the row player, columns
of the column player), and the costs are minus these payoffs.

* The third column is beaten by the even mixture of the first two columns but by neither of them
  alone. Round $1$ removes it and the third row, round $2$ the second row, and round $3$ the second
  column.
* For all positive rates, the probabilities of these actions are at most $C e^{-rt}$, and those of
  the first row and of the first column tend to $1$.

The examples assume only that the rates are positive; every hypothesis of the theorems is proved. -/

namespace CSLibExtTest.MachineLearning.HedgeIteratedDeletion

open _root_.Cslib.MachineLearning.HedgeIteratedDeletion
open _root_.Cslib.MachineLearning.Hedge
open _root_.MathlibExt.GameTheory
open Convexity Filter Topology

-- The payoffs `pay i x y` of player `i` when the row player plays `x` and the column player `y`.
private def pay : Fin 2 → Fin 3 → Fin 3 → ℝ :=
  ![![![2, 2, 0], ![1, 1, 3], ![-1, -1, -1]], ![![3, 0, 1], ![0, 3, 1], ![2, 2, 1]]]

-- The costs, minus the payoffs, lie in `[-3, 3]`.
private def cost (i : Fin 2) (s : Fin 2 → Fin 3) : Set.Icc (-3 : ℝ) 3 :=
  ⟨-pay i (s 0) (s 1), by
    constructor <;> generalize s 0 = x <;> generalize s 1 = y <;>
      fin_cases i <;> fin_cases x <;> fin_cases y <;> norm_num [pay]⟩

-- Both players have three actions.
private theorem hn : ∀ _ : Fin 2, 0 < 3 := fun _ => by norm_num

-- The game with payoffs `pay`.
private def G : StrategicGame (Fin 2) (fun _ => Fin 3) :=
  StrategicGame.ofCost (fun j s => (cost j s : ℝ)) fun _ => ⟨⟨0, by norm_num⟩⟩

-- The payoffs of `G`.
private theorem payoff_G (i : Fin 2) (s : Fin 2 → Fin 3) : G.payoff i s = pay i (s 0) (s 1) := by
  simp [G, StrategicGame.ofCost, cost]

-- The mixed strategy with weights `w`.
private noncomputable def mix (w : Fin 3 → ℝ) (h0 : ∀ b, 0 ≤ w b) (h1 : ∑ b, w b = 1) :
    StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights w h0 h1

-- The weights of `mix`.
private theorem mix_weights (w : Fin 3 → ℝ) (h0 : ∀ b, 0 ≤ w b) (h1 : ∑ b, w b = 1) (b : Fin 3) :
    (mix w h0 h1).weights b = w b := by
  simp [mix]

-- Round `1` deletes the third column, beaten by the even mixture of the first two.
private theorem col2_out : (2 : Fin 3) ∉ G.strictDeletionRound 1 1 := by
  rw [StrategicGame.mem_strictDeletionRound_succ]
  rintro ⟨-, h⟩
  refine h ⟨mix ![1 / 2, 1 / 2, 0] (fun b => by fin_cases b <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num), fun b _ => by simp, fun σ _ => ?_⟩
  simp only [payoff_G, mix_weights, Fin.sum_univ_three, Function.update_self,
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  generalize σ 0 = x
  fin_cases x <;> norm_num [pay]

-- Neither the first nor the second column alone beats the third: the first loses to it against the
-- second row and the second against the first row.
example : pay 1 1 0 < pay 1 1 2 ∧ pay 1 0 1 < pay 1 0 2 := by
  norm_num [pay]

-- Round `1` deletes the third row, beaten by the first.
private theorem row2_out : (2 : Fin 3) ∉ G.strictDeletionRound 1 0 := by
  rw [StrategicGame.mem_strictDeletionRound_succ]
  rintro ⟨-, h⟩
  refine h ⟨mix ![1, 0, 0] (fun b => by fin_cases b <;> norm_num)
    (by simp [Fin.sum_univ_three]), fun b _ => by simp, fun σ _ => ?_⟩
  simp only [payoff_G, mix_weights, Fin.sum_univ_three, Function.update_self,
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  generalize σ 1 = y
  fin_cases y <;> norm_num [pay]

-- An action that is a best reply to a pure opponent action that is still present stays.
private theorem mem_succ {k : ℕ} {i : Fin 2} {a : Fin 3} (ha : a ∈ G.strictDeletionRound k i)
    (σ : Fin 2 → Fin 3) (hσ : ∀ j ∈ Finset.univ.erase i, σ j ∈ G.strictDeletionRound k j)
    (hmax : ∀ b, G.payoff i (Function.update σ i b) ≤ G.payoff i (Function.update σ i a)) :
    a ∈ G.strictDeletionRound (k + 1) i :=
  G.mem_strictDeletionRound_succ.2
    ⟨ha, G.not_isStrictlyDominatedIn_of_forall_le σ hσ fun b _ => hmax b⟩

-- The other player of two.
private theorem erase_eq (i : Fin 2) : Finset.univ.erase i = {1 - i} := by
  fin_cases i <;> decide

-- The first row survives round `1`: it is the best reply to the first column.
private theorem row0_mem1 : (0 : Fin 3) ∈ G.strictDeletionRound 1 0 :=
  mem_succ (by simp) (fun _ => 0) (fun j _ => by simp) fun b => by
    simp only [payoff_G, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    fin_cases b <;> norm_num [pay]

-- The second row survives round `1`: it is the best reply to the third column.
private theorem row1_mem1 : (1 : Fin 3) ∈ G.strictDeletionRound 1 0 :=
  mem_succ (by simp) (fun _ => 2) (fun j _ => by simp) fun b => by
    simp only [payoff_G, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    fin_cases b <;> norm_num [pay]

-- The first column survives rounds `1` and `2`: it is the best reply to the first row.
private theorem col0_mem1 : (0 : Fin 3) ∈ G.strictDeletionRound 1 1 :=
  mem_succ (by simp) (fun _ => 0) (fun j _ => by simp) fun b => by
    simp only [payoff_G, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    fin_cases b <;> norm_num [pay]

private theorem col0_mem2 : (0 : Fin 3) ∈ G.strictDeletionRound 2 1 :=
  mem_succ col0_mem1 (fun _ => 0) (fun j hj => by
    rw [erase_eq, Finset.mem_singleton] at hj
    subst hj
    exact row0_mem1) fun b => by
    simp only [payoff_G, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    fin_cases b <;> norm_num [pay]

-- The first row survives round `2`: it is the best reply to the first column.
private theorem row0_mem2 : (0 : Fin 3) ∈ G.strictDeletionRound 2 0 :=
  mem_succ row0_mem1 (fun _ => 0) (fun j hj => by
    rw [erase_eq, Finset.mem_singleton] at hj
    subst hj
    exact col0_mem1) fun b => by
    simp only [payoff_G, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    fin_cases b <;> norm_num [pay]

-- Round `2` deletes the second row, beaten by the first once the third column is gone.
private theorem row1_out : (1 : Fin 3) ∉ G.strictDeletionRound 2 0 := by
  rw [StrategicGame.mem_strictDeletionRound_succ]
  rintro ⟨-, h⟩
  refine h ⟨mix ![1, 0, 0] (fun b => by fin_cases b <;> norm_num)
    (by simp [Fin.sum_univ_three]), fun b hb => ?_, fun σ hσ => ?_⟩
  · fin_cases b
    · exact row0_mem1
    · simp [mix_weights] at hb
    · simp [mix_weights] at hb
  · have h1 : σ 1 ∈ G.strictDeletionRound 1 1 := hσ 1 (by decide)
    simp only [payoff_G, mix_weights, Fin.sum_univ_three, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    generalize σ 1 = y at h1
    fin_cases y
    · norm_num [pay]
    · norm_num [pay]
    · exact absurd h1 col2_out

-- Round `3` deletes the second column, beaten by the first once only the first row is left.
private theorem col1_out : (1 : Fin 3) ∉ G.strictDeletionRound 3 1 := by
  rw [StrategicGame.mem_strictDeletionRound_succ]
  rintro ⟨-, h⟩
  refine h ⟨mix ![1, 0, 0] (fun b => by fin_cases b <;> norm_num)
    (by simp [Fin.sum_univ_three]), fun b hb => ?_, fun σ hσ => ?_⟩
  · fin_cases b
    · exact col0_mem2
    · simp [mix_weights] at hb
    · simp [mix_weights] at hb
  · have h0 : σ 0 ∈ G.strictDeletionRound 2 0 := hσ 0 (by decide)
    simp only [payoff_G, mix_weights, Fin.sum_univ_three, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    generalize σ 0 = x at h0
    fin_cases x
    · norm_num [pay]
    · exact absurd h0 row1_out
    · exact absurd h0.1 row2_out

-- After round `3` the first row is the only row left.
private theorem round3_row : G.strictDeletionRound 3 0 = {0} := by
  ext b
  rw [Set.mem_singleton_iff]
  constructor
  · intro hb
    fin_cases b
    · rfl
    · exact absurd hb.1 row1_out
    · exact absurd hb.1.1 row2_out
  · rintro rfl
    exact mem_succ row0_mem2 (fun _ => 0) (fun j hj => by
      rw [erase_eq, Finset.mem_singleton] at hj
      subst hj
      exact col0_mem2) fun b => by
      simp only [payoff_G, Function.update_self,
        Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      fin_cases b <;> norm_num [pay]

-- After round `3` the first column is the only column left.
private theorem round3_col : G.strictDeletionRound 3 1 = {0} := by
  ext b
  rw [Set.mem_singleton_iff]
  constructor
  · intro hb
    fin_cases b
    · rfl
    · exact absurd hb col1_out
    · exact absurd hb.1.1 col2_out
  · rintro rfl
    exact mem_succ col0_mem2 (fun _ => 0) (fun j hj => by
      rw [erase_eq, Finset.mem_singleton] at hj
      subst hj
      exact row0_mem2) fun b => by
      simp only [payoff_G, Function.update_self,
        Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      fin_cases b <;> norm_num [pay]

-- For all positive rates, the probabilities of the third column, the third row, the second row and
-- the second column are at most `C e^{-rt}`.
example (η : Fin 2 → Set.Ioi (0 : ℝ)) :
    (∃ C r : ℝ, 0 < r ∧ ∀ t : ℕ, (gameDynamics hn cost η t 1).2.weights 2 ≤ C * Real.exp (-r * t)) ∧
    (∃ C r : ℝ, 0 < r ∧ ∀ t : ℕ, (gameDynamics hn cost η t 0).2.weights 2 ≤ C * Real.exp (-r * t)) ∧
    (∃ C r : ℝ, 0 < r ∧ ∀ t : ℕ, (gameDynamics hn cost η t 0).2.weights 1 ≤ C * Real.exp (-r * t)) ∧
    ∃ C r : ℝ, 0 < r ∧ ∀ t : ℕ, (gameDynamics hn cost η t 1).2.weights 1 ≤ C * Real.exp (-r * t) :=
  ⟨exists_weight_le_exp hn cost η col2_out, exists_weight_le_exp hn cost η row2_out,
    exists_weight_le_exp hn cost η row1_out, exists_weight_le_exp hn cost η col1_out⟩

-- For all positive rates, the probabilities of the first row and of the first column tend to `1`.
example (η : Fin 2 → Set.Ioi (0 : ℝ)) :
    Tendsto (fun t => (gameDynamics hn cost η t 0).2.weights 0) atTop (𝓝 1) ∧
      Tendsto (fun t => (gameDynamics hn cost η t 1).2.weights 0) atTop (𝓝 1) :=
  ⟨tendsto_weight_one hn cost η round3_row, tendsto_weight_one hn cost η round3_col⟩

end CSLibExtTest.MachineLearning.HedgeIteratedDeletion
