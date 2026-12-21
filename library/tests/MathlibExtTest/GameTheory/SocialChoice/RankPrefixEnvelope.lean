/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.RankPrefixEnvelope
import Mathlib.Tactic

open MathlibExt.GameTheory.RankPrefixEnvelope

example : margin 2 (fun j => if j=0 then 1 else if j=1 then -2 else 1)
    (fun j => if j=0 then 1 else 0) = 1 := by norm_num [margin, Finset.sum_range_succ]

-- With one proper prefix (`n = 1`, `l = u = 0`) the margins form the single point `h 0`.
example (h : ℕ → ℝ) :
    {z : ℝ | ∃ a : ℕ → ℝ, a 0 = 1 ∧ a 1 = 0 ∧ (∀ j < 1, a (j + 1) ≤ a j) ∧ margin 1 h a = z} =
      Set.Icc (pref h 0) (pref h 0) :=
  attainable 1 h 0 0 (by norm_num) (by norm_num) (fun j hj => by
    obtain rfl : j = 0 := by omega
    exact ⟨le_rfl, le_rfl⟩)
