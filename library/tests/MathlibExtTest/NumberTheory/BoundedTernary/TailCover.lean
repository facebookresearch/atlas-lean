/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.TailCover
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary.Cylinder

example : ∃ S : Finset ℝ, S.card ≤ 33 ∧ ∀ k : ℕ, 4 ≤ k →
    ∀ x : ℝ, ((start 0).child k).Contains x → ∃ y ∈ S, |x - y| ≤ 1/16 := by
  exact (start 0).tail_cover (by norm_num) (by decide : 0 < 4) (by norm_num [width, start])
