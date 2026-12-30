/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.ErdosProblem22
import MathlibExt.GraphTheory.RamseyTuranK4.DistanceGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests of the critical-density theorem and its geometric graph

The graph-existence bound specializes to a fixed independence allowance, and the proved
empty-graph example remains available after promotion. The two copies of an antipodal pair
give a four-cycle. Reserving one endpoint removes its same-side edge and adds the missing
cross edge, without creating a four-clique.
-/

noncomputable section

open MathlibExt.GraphTheory.RamseyTuranK4

open MathlibExt.GraphTheory.ErdosProblem22Wanted in
example : (⊥ : SimpleGraph (Fin 4)).CliqueFree 4 ∧
    (((⊥ : SimpleGraph (Fin 4)).edgeFinset.card : ℝ)) ≤ (1 / 8 + 1 / 100) * 4 ^ 2 := by
  exact_mod_cast test_bot 4 (1 / 100) (by norm_num)

open Classical Filter MathlibExt.GraphTheory.ErdosProblem22Wanted in
example : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
    (G.indepNum : ℝ) ≤ (1 / 100) * n ∧ (n : ℝ) ^ 2 / 8 ≤ G.edgeFinset.card :=
  conjecture_holds.1 (1 / 100) (by norm_num)

private def side (v : Bool × Bool) : Bool := v.1
private def position (v : Bool × Bool) : ℝ := if v.2 then 1 else -1
private def base := distanceGraph side (fun _ ↦ false) position (1 / 8)
private def modified := distanceGraph side (fun v ↦ !v.1 && !v.2) position (1 / 8)

example : base.Adj (false, false) (false, true) := by
  norm_num [base, distanceGraph, side, position, Real.dist_eq]

example : base.Adj (false, true) (true, true) := by
  simp [base, distanceGraph, side, position]
  linarith [Real.one_lt_sqrt_two]

example : ¬base.Adj (false, false) (true, true) := by
  norm_num [base, distanceGraph, side, position, Real.dist_eq]
  linarith [Real.sqrt_two_lt_three_halves]

example : ¬modified.Adj (false, false) (false, true) := by
  simp [modified, distanceGraph, side]

example : modified.Adj (false, false) (true, true) := by
  simp [modified, distanceGraph, side]

example : modified.CliqueFree 4 := by
  apply distanceGraph_cliqueFree _ (by norm_num) (by norm_num)
  intro v
  rcases v with ⟨_, b⟩
  cases b <;> norm_num [position]
