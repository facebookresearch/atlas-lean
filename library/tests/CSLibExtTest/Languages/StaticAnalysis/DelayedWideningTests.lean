/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.DelayedWidening
import Mathlib.Order.Nat

/-! # Boundary cases for the delay and the stopping guard -/

open Cslib.StaticAnalysis

-- With no delay, the very first step can widen.
example : delayedWidenIterate Nat.succ (fun _ _ => 10) 0 1 = 10 := by
  simp [delayedWidenIterate]

-- With delay two, step two is still exact; step three widens.
example : let u := delayedWidenIterate Nat.succ (fun _ _ => 10) 2
    u 2 = 2 ∧ u 3 = 10 := by
  simp [delayedWidenIterate]

-- A successful guard takes precedence even at the threshold.
example : delayedWidenIterate (fun _ : ℕ => 1) (fun _ _ => 10) 1 2 = 1 := by
  simp [delayedWidenIterate]
