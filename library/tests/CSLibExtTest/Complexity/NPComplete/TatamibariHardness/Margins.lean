/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Margins

open MetaMathlibExt.Complexity.NPComplete.Tatamibari Block

-- An empty conjunction is feasible even when it has no variables.
example : TatamibariFeasible (board 0 (fun _ _ => none) 0).enclosed :=
  (board_enclosed _ _ _).2.mpr ⟨[], rfl, by simp⟩

-- One empty clause has no solution, including with the two strips in place.
example : ¬TatamibariFeasible (board 0 (fun _ _ => none) 1).enclosed := by
  intro h
  obtain ⟨v, hv, hc⟩ := (board_enclosed _ _ _).2.mp h
  rw [List.length_eq_zero_iff.mp hv] at hc
  exact Bool.false_ne_true (hc 0 (by decide))
