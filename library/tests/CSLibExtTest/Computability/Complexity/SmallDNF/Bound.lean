/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.SmallDNF.Bound
import Mathlib.Tactic.Positivity

open Cslib.Complexity.Classes.SmallDNF

-- At the smallest input size and depth two, the final dimension must round to zero.
example : ∃ k : ℕ, 0 < k ∧ ∃ r : ℕ, 2 ^ 33 * ((2 ^ 33 * k) ^ 1 * r) ≤ 1 ∧ r = 0 := by
  obtain ⟨k, r, hk, hr, _⟩ := parameters (n := 1) (s := 1) (d := 2) le_rfl le_rfl le_rfl
  refine ⟨k, hk, r, hr, ?_⟩
  by_contra! hp
  have hr' : 0 < r := Nat.pos_of_ne_zero hp
  have : 0 < (2 ^ 33 * k) ^ 1 * r := by positivity
  change 2 ^ 33 * ((2 ^ 33 * k) ^ 1 * r) ≤ 1 at hr
  omega
