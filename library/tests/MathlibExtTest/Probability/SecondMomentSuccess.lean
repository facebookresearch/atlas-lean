/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SecondMomentSuccess
import Mathlib.Tactic

open MathlibExt.Probability.SecondMomentSuccess

-- A lottery paying four on a quarter of the trials has moments one and four.
example : Realizes (1 / 4) 1 4 1 (fun _ => 1 / 4) (fun _ => 4) := by
  norm_num [Realizes]

example : IsGreatest ((fun p : ℝ => (1 - p) ^ 2) '' {p | ∃ n w x, Realizes p 1 4 n w x})
    (9 / 16) := by
  convert (envelope (μ := 1) (ν := 4) (by norm_num) (by norm_num) 2).2 using 1; norm_num
