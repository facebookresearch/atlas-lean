/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ActionWithdrawalSaddles
import Mathlib.Tactic

open MathlibExt.GameTheory

example : LocalPureSaddle.Pure (fun i j : Bool => if i=j then (1 : ℝ) else 0) {true} {true}
    true true := by
  simp [LocalPureSaddle.Pure, IsSaddlePointOn, Function.swap]
