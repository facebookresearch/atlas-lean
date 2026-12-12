/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CoinRiskExtraToss
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : ¬ ∃ h : ℕ → ℝ, ∀ t > 0,
    (∑ k ∈ range 3, (Nat.choose 2 k : ℝ) * t ^ k * h k) / (1 + t) ^ 2 =
      (∑ k ∈ range 3, (Nat.choose 2 k : ℝ) * t ^ k *
        ((if k = 2 then 1 else 0) - t / (1 + t)) ^ 2) / (1 + t) ^ 2 := by
  intro h
  have bad := (coin_risk_extra_toss 2 (by decide) (fun j => if j = 2 then 1 else 0)).2.mp h
  norm_num [Finset.sum_range_succ, Nat.choose] at bad
