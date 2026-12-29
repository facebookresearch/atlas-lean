/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GrowingDoubleStraddleContrast
import Mathlib.Tactic

open InformationTheory

-- A balanced pair of tails and an unequal pair yield a growing difference beyond three draws.
example (n : ℕ) :
    let excess := fun k : ℕ =>
      (1-(1-1/8:ℝ)^k-(1-3/8:ℝ)^k+(1/2:ℝ)^k) -
      3/4*(1-2*(3/4:ℝ)^k+(1/2:ℝ)^k)
    excess (n+3) < excess (n+4) := by
  have h := @growing_double_straddle_contrast (1/8) (3/8) (1/4) (1/4) 0 1 0 (3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  have t := ((h (by norm_num) (by norm_num) (by norm_num)).2.2.2 (by norm_num)).2 n
  norm_num at t ⊢; linarith
