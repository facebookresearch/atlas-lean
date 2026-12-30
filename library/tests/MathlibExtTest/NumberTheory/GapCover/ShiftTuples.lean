/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.ShiftTuples
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.GapCover

example : shiftTuple 2 3 7 1 = {1, 15, 29} := by decide

example : shiftTuple 2 3 7 1 ∩ shiftTuple 2 3 11 7 = {29} := by
  have H : BoxShape {7, 11} {80} 2 3 80 := by
    constructor <;> simp [primorial_two]; norm_num
  exact H.inter_eq (by decide) (by decide) (by decide) (by decide) (by decide)

example (n y : ℕ) :
    #{m ∈ Icc 1 y | ¬ Disjoint (shiftTuple 2 3 7 n) (shiftTuple 2 3 7 m)} ≤ 9 :=
  card_intersecting_starts _ _ _ _ _
