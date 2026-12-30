/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.CappedVotes
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.GapCover

example (p n : ℕ) : capped 2 (fun _ _ => 1) p n = 1 / 2 := by
  norm_num [capped]

example (p n : ℕ) : capped 2 (fun _ _ => 1 / 4) p n = 1 / 4 := by
  norm_num [capped]

example (p : ℕ) (v : ℕ → ℕ → ℝ) (h : ∑ n ∈ Icc 1 5, v p n = 3) :
    ∑ n ∈ Icc 1 5, (v p n - capped 5 v p n) = 2 := by
  rw [(sum_capped 5 v p).2, h]
  norm_num
