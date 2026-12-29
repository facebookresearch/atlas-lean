/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DiscreteNetworkSIRS
import Mathlib.Tactic.NormNum

/-! # Tests for discrete-time network SIRS -/

open DiscreteNetworkSIRS

-- A transmission and a recovery in the same step on a single edge.
example : transition (⊤ : SimpleGraph (Fin 2)) (1 / 2) (1 / 3) 1 ![0, 1] ![1, 2] = 1 / 6 := by
  have hN : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
  norm_num [transition, nodeProb, Fin.prod_univ_two, -SimpleGraph.neighborFinset_top, hN,
    Finset.filter_singleton]

-- Two infected neighbours: the nonlinear infection probability is strictly below its bound.
example :
    let G := (⊤ : SimpleGraph (Fin 3))
    let p : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (0, ![0, 1, 1])
    (meanField G (1 / 2) 1 1 p).2 0 = 3 / 4 ∧ (linearStep G (1 / 2) 1 1 p).2 0 = 1 := by
  have hN : (⊤ : SimpleGraph (Fin 3)).neighborFinset 0 = {1, 2} := by decide
  norm_num [meanField, linearStep, -SimpleGraph.neighborFinset_top, hN]

-- The recovered singleton is absorbing precisely at zero immunity loss.
example (γ : ℝ) :
    transition (⊥ : SimpleGraph (Fin 1)) 1 1 γ (fun _ => 2) (fun _ => 2) = 1 ↔ γ = 0 := by
  simp [transition, nodeProb]

-- An isolated susceptible stays susceptible even at full transmission probability.
example : transition (⊥ : SimpleGraph (Fin 1)) 1 1 1 0 0 = 1 := by
  exact (transition_self_eq_one_iff _ ⟨zero_le_one, le_rfl⟩ ⟨zero_lt_one, le_rfl⟩
    ⟨zero_lt_one, le_rfl⟩ _).mpr rfl
