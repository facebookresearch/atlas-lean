/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.OptimisticHedgeConvergence
import MathlibExt.GameTheory.TwoByTwo

/-!
# Tests for the last-iterate convergence of optimistic Hedge

Two games with costs in `[0, 1]` and a unique Nash equilibrium: matching pennies, whose
equilibrium is fully mixed, and a game with a strictly dominant row, whose equilibrium is pure.
-/

namespace MathlibExtTest.GameTheory.OptimisticHedgeConvergence

open Filter Topology Convexity
open MathlibExt.GameTheory.LemkeHowsonWanted (IsBimatrixNash)
open MathlibExt.GameTheory.OptimisticHedge (optimisticHedge)
open MathlibExt.GameTheory.TwoByTwo
open WantedExt.GameTheory.OptimisticHedgeLastIterate

/-- The row player's payoffs in matching pennies: `1` if the two actions match, `0` otherwise.
The row player pays `1` minus this payoff and the column player pays the payoff. -/
def pennies : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

/-- The costs of matching pennies: one minus the payoff for the row player, the payoff for the
column player. -/
def penniesCost (i : Fin 2) (s : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then 1 - pennies (s 0) (s 1) else pennies (s 0) (s 1)

theorem penniesCost_mem (i : Fin 2) (s : Fin 2 → Fin 2) :
    0 ≤ penniesCost i s ∧ penniesCost i s ≤ 1 := by
  unfold penniesCost pennies
  split_ifs <;> norm_num

/-- A game with payoffs `1/2, 1` against the two columns for the first row and `0, 1/2` for the
second, so that the first row is strictly dominant and the column player answers it with the first
column. -/
noncomputable def dominance : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1], ![0, 1 / 2]]

/-- The costs of the dominance game: one minus the payoff for the row player, the payoff for the
column player. -/
noncomputable def dominanceCost (i : Fin 2) (s : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then 1 - dominance (s 0) (s 1) else dominance (s 0) (s 1)

theorem dominance_mem (i j : Fin 2) : 0 ≤ dominance i j ∧ dominance i j ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [dominance]

theorem dominanceCost_mem (i : Fin 2) (s : Fin 2 → Fin 2) :
    0 ≤ dominanceCost i s ∧ dominanceCost i s ≤ 1 := by
  have := dominance_mem (s 0) (s 1)
  unfold dominanceCost
  split_ifs <;> constructor <;> linarith

/-- The uniform mixed strategy on two actions. -/
noncomputable def uniform : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num)

theorem eq_uniform_iff (x : StdSimplex ℝ (Fin 2)) : x = uniform ↔ x.weights 0 = 1 / 2 := by
  refine ⟨fun h => by simp [h, uniform], fun h => StdSimplex.ext (Finsupp.ext ?_)⟩
  have := x.total_fin_two
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [uniform, StdSimplex.ofWeights_weights] <;>
    linarith

theorem eq_single_zero_iff (x : StdSimplex ℝ (Fin 2)) :
    x = StdSimplex.single 0 ↔ x.weights 0 = 1 := by
  refine ⟨fun h => by simp [h], fun h => StdSimplex.ext (Finsupp.ext ?_)⟩
  have := x.total_fin_two
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [StdSimplex.weights_single] <;>
    simp <;> linarith

-- The unique Nash equilibrium of matching pennies is the pair of uniform strategies.
theorem pennies_unique (x y : StdSimplex ℝ (Fin 2)) :
    IsBimatrixNash pennies (fun i j => 1 - pennies i j) x y ↔ x = uniform ∧ y = uniform := by
  rw [isBimatrixNash_iff_of_crossing _ _ _ _ (by norm_num [rowGap, pennies])
    (by norm_num [colGap, pennies]), eq_uniform_iff, eq_uniform_iff]
  norm_num [rowGap, colGap, pennies]

-- The unique Nash equilibrium of the dominance game is the pure pair of first actions.
theorem dominance_unique (x y : StdSimplex ℝ (Fin 2)) :
    IsBimatrixNash dominance (fun i j => 1 - dominance i j) x y ↔
      x = StdSimplex.single 0 ∧ y = StdSimplex.single 0 := by
  rw [isBimatrixNash_iff_of_row_dominance _ _ _ _ (by norm_num [rowGap, dominance])
    (by norm_num [colGap, dominance]) (by norm_num [colGap, dominance]), eq_single_zero_iff,
    eq_single_zero_iff]
  norm_num [rowGap, colGap, dominance]

-- In matching pennies, optimistic Hedge at the step size `1/8` (which the wanted statement, with
-- its strict bound `η < η₀`, does not cover) plays each first action with probability tending to
-- `1/2`.
example (h : (0 : ℝ) < 1 / 8) :
    Tendsto (fun t => (optimisticHedge 2 (fun _ => 2) penniesCost penniesCost_mem (1 / 8) h).1.1
      t 0 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun t => (optimisticHedge 2 (fun _ => 2) penniesCost penniesCost_mem (1 / 8) h).1.1
      t 1 0) atTop (𝓝 (1 / 2)) := by
  have hconv := optimisticHedge_tendsto_of_unique_of_le (fun _ => 2) pennies penniesCost
    penniesCost_mem (fun s => by simp [penniesCost]) (fun s => by simp [penniesCost]) uniform
    uniform pennies_unique (1 / 8) h le_rfl
  refine ⟨?_, ?_⟩
  · simpa [uniform] using tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hconv) 0
  · simpa [uniform] using tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hconv) 0

-- In the dominance game, whose equilibrium is pure, optimistic Hedge at step size `1/10` plays the
-- dominant row and the column player's best reply with probabilities tending to `1`, although
-- every iterate is fully mixed.
example (h : (0 : ℝ) < 1 / 10) :
    Tendsto (fun t => (optimisticHedge 2 (fun _ => 2) dominanceCost dominanceCost_mem (1 / 10)
      h).1.1 t 0 0) atTop (𝓝 1) ∧
    Tendsto (fun t => (optimisticHedge 2 (fun _ => 2) dominanceCost dominanceCost_mem (1 / 10)
      h).1.1 t 1 0) atTop (𝓝 1) := by
  have hconv := optimisticHedge_tendsto_of_unique_of_le (fun _ => 2) dominance dominanceCost
    dominanceCost_mem (fun s => by simp [dominanceCost]) (fun s => by simp [dominanceCost])
    (StdSimplex.single 0) (StdSimplex.single 0) dominance_unique (1 / 10) h (by norm_num)
  refine ⟨?_, ?_⟩
  · simpa using tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hconv) 0
  · simpa using tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hconv) 0

-- The retired wanted statement applies to matching pennies with costs in `[0, 1]`: some positive
-- threshold `η₀` bounds the step sizes for which it guarantees convergence.
example : ∃ η₀ : ℝ, 0 < η₀ :=
  have h := optimisticHedge_tendsto_of_unique (fun _ => 2) pennies penniesCost penniesCost_mem
    (fun s => by simp [penniesCost]) (fun s => by simp [penniesCost]) uniform uniform
    pennies_unique
  ⟨h.choose, h.choose_spec.1⟩

end MathlibExtTest.GameTheory.OptimisticHedgeConvergence
