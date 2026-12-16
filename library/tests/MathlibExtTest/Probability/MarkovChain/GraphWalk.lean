/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.GraphWalk
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open SimpleGraph Matrix

-- On a connected graph with at least two vertices, the no-isolated-vertices hypothesis
-- follows from connectivity. It does not require aperiodicity or regularity.
example {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) :
    let π := fun i ↦ (G.degree i : ℝ) / (2 * G.edgeFinset.card)
    π ᵥ* G.simpleWalkMatrix = π :=
  (G.simpleWalk_degree_stationary (fun v ↦ hc.preconnected.degree_pos_of_nontrivial v)).2.2.2

-- The three-vertex path has twice as much stationary mass in the middle as at either end.
example : ![1 / 4, 1 / 2, 1 / 4] ᵥ* (pathGraph 3).simpleWalkMatrix = ![1 / 4, 1 / 2, 1 / 4] := by
  have h := ((pathGraph 3).simpleWalk_degree_stationary (by decide)).2.2.2
  have weights : (fun i ↦ ((pathGraph 3).degree i : ℝ) / (2 * (pathGraph 3).edgeFinset.card)) =
      ![1 / 4, 1 / 2, 1 / 4] := by
    have he : (pathGraph 3).edgeFinset.card = 2 := by decide
    have hd : ∀ i, (pathGraph 3).degree i = ![1, 2, 1] i := by decide
    funext i
    simp only [he, hd]
    fin_cases i <;> norm_num
  simpa only [weights] using h

-- There is no transition to a uniformly chosen neighbor in a singleton simple graph.
example : (⊥ : SimpleGraph (Fin 1)).simpleWalkMatrix 0 0 = 0 := by simp [simpleWalkMatrix]
