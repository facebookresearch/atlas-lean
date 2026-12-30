/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.VoteMoment
import Mathlib.Tactic

open Finset Real MathlibExt.NumberTheory.GapCover
open scoped BigOperators

example (Z : Bool → ℝ) (h : 𝔼 x, (Z x - 1 / 2) ^ 2 ≤ 1 / 8) :
    𝔼 x, max (Z x - 1) 0 ≤ 1 / 5 := by
  have he := vote_excess (s := 1 / 2) (ε := 1 / 10) Z (by norm_num) le_rfl (by norm_num)
    (by norm_num; exact h)
  norm_num at he
  exact he

example : (𝔼 _ : Bool, ((1 : ℝ) * exp (-2))) ≤ 1 * (exp (-1) + 16 * 0) := by
  exact vote_miss (s := 2) (fun _ : Bool => 1) (fun _ => 2) zero_lt_one le_rfl
    (by simp) (by norm_num) (by simp) le_rfl (by norm_num) (by norm_num)
