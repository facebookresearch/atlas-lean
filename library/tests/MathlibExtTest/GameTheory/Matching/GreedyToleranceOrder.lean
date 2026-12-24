/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.GreedyToleranceOrder
import Mathlib.Tactic

open MathlibExt.GameTheory.GreedyToleranceOrder

example : ¬∃ l, Run (fun a b : Bool => if a=b then 1 else 3) 1 Finset.univ l := by
  rw [(criterion ..).1]; intro h; have z := h true (by simp) false (by simp); norm_num at z
