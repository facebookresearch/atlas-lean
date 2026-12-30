/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiveVoteNoiseOrder
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (r : ℝ) (hr : r∈Set.Ioo (0:ℝ) 1) :
    let E := fun (u : ℝ) (f : ℝ → ℝ) => ((1+u)*f 1+(1-u)*f (-1))/2
    let M := fun a b c d e => E a fun x => E b fun y => E c fun z => E d fun w =>
      E e fun v => if 0<x+y+z+w+v then (1:ℝ) else -1
    M (r*(3/4)) (r*(3/4)) (r*(3/4)) (r*(3/4)) (r*(-1))=r*M (3/4) (3/4) (3/4) (3/4) (-1) ↔
      r^2=7/9 := by
  intro E M
  have h := (five_vote_noise_order (3/4) (3/4) (3/4) (3/4) (-1) (by norm_num)).1 r hr
  convert h using 2; norm_num
