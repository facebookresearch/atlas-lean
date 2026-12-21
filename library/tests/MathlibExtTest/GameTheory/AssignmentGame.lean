/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AssignmentGame
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.AssignmentGame

-- A nonintegral split of the surplus is stable: both agents are paid and the edge is tight.
example : Outcome (fun _ _ : Unit => 2) (fun _ => {()}) (fun _ => 1 / 2) (fun _ => 3 / 2) ∧
    Stable (fun _ _ : Unit => 2) (fun _ => 1 / 2) (fun _ => 3 / 2) := by
  refine ⟨⟨⟨fun i _ k _ h => (h (Subsingleton.elim i k)).elim, by simp⟩, by norm_num,
    by norm_num, by norm_num, by simp, ?_⟩, ?_⟩
  · intro j h; exact (h () (by cases j; simp)).elim
  · intro i j; norm_num

-- A zero-weight market can leave everyone unmatched at a stable optimum.
example : MaximumMatching (fun _ _ : Unit => 0) (fun _ => ∅) ∧
    MinimumCover (fun _ _ : Unit => 0) (fun _ => 0) (fun _ => 0) := by
  apply (stable_iff (by simp) ?_).mp
  · intro i j; norm_num
  · refine ⟨⟨fun i _ k _ _ => by simp, by simp⟩, by simp, by simp, ?_, by simp, by simp⟩
    simp

-- A single positive unmatched pair blocks even though zero payments are feasible as an outcome.
example : Outcome (fun _ _ : Unit => 1) (fun _ => ∅) (fun _ => 0) (fun _ => 0) ∧
    ¬ Stable (fun _ _ : Unit => 1) (fun _ => 0) (fun _ => 0) := by
  constructor
  · refine ⟨⟨fun i _ k _ _ => by simp, by simp⟩, by simp, by simp, ?_, by simp, by simp⟩
    simp
  · intro h; have := h () (); norm_num at this
