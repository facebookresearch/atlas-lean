/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.BayesianNMFClustering
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for Bayesian NMF soft clustering -/

namespace WantedExt.Biology.BayesianNMFClusteringWanted.Tests

/-- An association of `-2` goes to the negative column only. -/
example : signSplit (fun _ _ => -2 : Fin 1 → Fin 1 → ℝ) 0 (0, true) = 0 ∧
    signSplit (fun _ _ => -2 : Fin 1 → Fin 1 → ℝ) 0 (0, false) = 2 := by
  norm_num [signSplit]

/-- Both indices tied for the highest weight are kept, and the third is not. -/
example : topWeights 1 (![1, 1, 0] : Fin 3 → ℝ) = {0, 1} := by
  ext i
  fin_cases i <;> simp [topWeights, Fin.forall_fin_succ]

/-- With zero associations, one component, one restart and unit hyperparameters, the retained fit
is admissible and its variance is at least the floor `2 / 7`. -/
example : ∃ p : Factors 1 1 1, Admissible p ∧ 2 / 7 ≤ p.2.2 0 := by
  let out := bayesianNMFClustering 1 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos one_pos
    (fun _ _ => 0) (fun _ _ => 1) (fun _ => 1) (fun _ _ => one_pos) (fun _ => one_pos) 1 1 1
    one_pos one_pos one_pos (fun _ => (fun _ _ => 0, fun _ _ => 0, fun _ => 1))
    (fun _ => ⟨fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ => one_pos⟩)
  obtain ⟨hadm, -, -, hfix⟩ := out.2.2.2.2.1 0
  have h := (hfix 0).2.1
  norm_num [varianceFloor, relevanceDenominator] at h
  exact ⟨_, hadm, h⟩

end WantedExt.Biology.BayesianNMFClusteringWanted.Tests
