/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.RandomPhase
import Mathlib.Tactic.NormNum

/-! # Fixation with a disconnected first phase and unequal strengths -/

open Finset SwitchingTemporalFixation RandomPhase

namespace RandomPhaseTest

private def loops : Network (Fin 2) where
  weight := 1
  nonneg := by intro i j; simp [Matrix.one_apply]; split <;> simp
  symm := Matrix.isSymm_one
  strength_pos := by intro i; simp [Matrix.one_apply]

private def mixing : Network (Fin 2) where
  weight := fun _ _ => 1
  nonneg := fun _ _ => zero_le_one
  symm := rfl
  strength_pos := by intro i; norm_num

private theorem joint : JointlyConnected loops mixing := by
  have h : (SimpleGraph.fromRel fun i j => 0 < (loops.weight + mixing.weight) i j) = ⊤ := by
    ext i j
    rw [SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    exact ⟨And.left, fun hij => ⟨hij, Or.inl (add_pos_of_nonneg_of_pos (loops.nonneg i j)
      (show 0 < mixing.weight i j from zero_lt_one))⟩⟩
  unfold JointlyConnected
  rw [h]
  exact SimpleGraph.connected_top

-- After copying on the disconnected graph a switch is certain. The return rate is one half.
example : hit loops mixing 2 (fun i => if i then 1 / 2 else 1) false {0} = 2 / 3 := by
  have h := isothermal loops mixing 1 2 2 (by norm_num) joint
    (by intro i; simp [loops, Matrix.one_apply]) (by intro i; norm_num [mixing])
  rw [h.2.1 _ (by intro i; cases i <;> norm_num)]
  norm_num [MathlibExt.Biology.PopulationGenetics.Moran.moranFixation]

-- The neutral probability is one half, not the totalized quotient zero.
example : fixation loops mixing 1 3 = 1 / 2 ∧ markovUniformFixation loops mixing 1 1 = 1 / 2 := by
  have h := isothermal loops mixing 1 2 1 zero_lt_one joint
    (by intro i; simp [loops, Matrix.one_apply]) (by intro i; norm_num [mixing])
  rw [h.1 3 (by decide), h.2.2.1 1 ⟨zero_lt_one, le_rfl⟩]
  norm_num [MathlibExt.Biology.PopulationGenetics.Moran.moranFixation]

end RandomPhaseTest
