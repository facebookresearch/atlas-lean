/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ContractLotteryBargaining
import Mathlib.Tactic

open MathlibExt.GameTheory.ContractLotteryBargaining

example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 + 2 * x) * (3 - 2 * x) ≤ 4 ∧ ((1 + 2 * x) * (3 - 2 * x)=4 ↔ x=1 / 2) := by
  have z := (crossing 1 3 2 2 (by norm_num) (by norm_num)).2 x hx
  norm_num at z; exact z
