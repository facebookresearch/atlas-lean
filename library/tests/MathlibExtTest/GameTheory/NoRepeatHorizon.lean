/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoRepeatHorizon
import Mathlib.Tactic

open MathlibExt.GameTheory.NoRepeat

-- Three moves visit four different position-turn pairs on a two-position board. The first move
-- stays at the same board position, but not with the same side to move.
example : Legal (X := Bool) (fun _ _ _ => True) {(false, false)} (false, false)
    [false, true, true] := by simp [Legal]

-- A second consecutive pass is forbidden even if the underlying move rule permits every move.
example : ¬ Legal (X := Bool) (fun _ _ _ => True) {(false, false)} (false, false)
    [false, false] := by simp [Legal]

example (l : List Bool) (h : Legal (fun _ _ _ => True) {(false, false)} (false, false) l) :
    l.length ≤ 3 := by
  have H := length_add_seen_le _ h
  simp only [Finset.card_singleton, Fintype.card_bool] at H; omega
