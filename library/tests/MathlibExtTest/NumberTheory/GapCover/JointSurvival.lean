/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.JointSurvival
import Mathlib.Tactic

open Finset Real MathlibExt.NumberTheory.GapCover
open scoped BigOperators

-- The quantitative condition permits two points in [0,4] with this cutoff.
example (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 200 < p)
    (hT : ∀ t ∈ T, t ≤ 4) (ht : T.card = 2)
    (hs : ∑ p ∈ S, 1 / (p : ℝ) ^ 2 ≤ 1 / 1000) :
    |(𝔼 a : Draw S, avoids a T) - survival S ^ 2| ≤ 1 / 5 * survival S ^ 2 := by
  have he : log 4 / log 2 = 2 := by
    have hl : 0 < log 2 := log_pos (by norm_num)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    field_simp
    norm_num
  rw [← ht]
  apply joint_survival hS (by decide) (by decide : 2 * 2 ≤ 200) ht.le hT (by norm_num)
  push_cast
  rw [he]
  linarith
