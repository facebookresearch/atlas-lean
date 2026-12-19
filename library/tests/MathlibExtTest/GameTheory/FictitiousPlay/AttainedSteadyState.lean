/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FictitiousPlay.AttainedSteadyState
import Mathlib.Tactic.NormNum

open Convexity MathlibExt.GameTheory.FictitiousPlay MathlibExt.GameTheory.LemkeHowsonWanted

-- One column; false pays 0 and true pays 1. No run plays false, so its pair satisfies
-- the universal absorption implication vacuously, but it is not a Nash equilibrium.
private def rowPay (i : Bool) (_ : Unit) : ℝ := if i then 1 else 0

example : Absorbing rowPay 0 false () ∧
    ¬ IsBimatrixNash rowPay 0 (StdSimplex.single false) (StdSimplex.single ()) := by
  constructor
  · intro s t h _
    have hb := s.row_best t true
    rw [h] at hb
    simp [score, rowPay] at hb
    linarith [s.massRow_pos, Nat.cast_nonneg (α := ℝ) t]
  · intro h
    have := h.1 (StdSimplex.single true)
    norm_num [bilinPayoff, rowPay, Finsupp.single_apply, StdSimplex.weights_single,
      Fintype.sum_bool] at this
