/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BooleanQuotaInterchange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset

example : ∃ A : ℕ → ℕ → Bool,
    2≤((range 3).filter (fun i => 2≤((range 3).filter fun j => A i j).card)).card ∧
    ((range 3).filter (fun j => 2≤((range 3).filter fun i => A i j).card)).card<2 := by
  obtain ⟨A,rows,cols⟩ := (boolean_quota_interchange 3 3 2 2 (by decide) (by decide)
    (by decide) (by decide)).2.1 (by decide) (by decide)
  exact ⟨A,rows,lt_of_not_ge cols⟩
