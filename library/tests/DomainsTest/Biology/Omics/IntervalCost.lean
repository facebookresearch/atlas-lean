/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.IntervalCost

/-! # Checks for the coding tree sweeps -/

open Domains.Biology.Omics.CodingTreeStructuralEntropy Domains.Biology.Omics.IntervalCost

private noncomputable def X : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else 1

private lemma data : IsHiCMatrix X := by
  refine ⟨fun i j => by simp [X, eq_comm], fun i j => ?_, fun i => by simp [X]⟩
  unfold X
  split <;> simp

-- The two-bin split is forced when exactly two leaves are required.
example : binarySplit 2 0 2 (1, 1) := by decide
example : ¬ binarySplit 2 0 2 (2, 1) := by decide

-- A height-zero first child can take only one leaf, and may exhaust the suffix.
example : firstSplit 0 1 1 2 (2, 1) := by decide
example : ¬ firstSplit 0 2 0 2 (2, 2) := by decide
example : firstSplit 1 2 0 2 (2, 2) := by decide

example : IsOptimal X 0 (codingTrees 2 2) (binary X 2 2 0 2).out :=
  ((costs X 2 1 data (by decide) (by decide) le_rfl).1 le_rfl).2.1

-- The upper budget need not be feasible as an exact budget.
example : IsOptimal X 0 (heightTreesAtMost 2 3 1) (result X 3 1).out := by
  obtain ⟨_, _, _, _, _, _, hs⟩ := (costs X 3 1 data (by decide) (by decide) le_rfl).2.1
  exact hs.1
