/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbundancyOutlaws

open MetaMathlibExt

example : ¬ ∃ n : ℕ, 0 < n ∧ n.abundancyIndex = 7 / 6 := by
  intro h
  exact (by decide : ¬Nat.Prime 6) ((succ_div_abundancy_iff_prime (k := 6) (by decide)).mp h)
