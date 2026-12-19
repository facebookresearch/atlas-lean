/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.WarOfAttrition
import Mathlib.Tactic.NormNum

/-! # Checks for Maynard Smith's war of attrition -/

open Domains.Biology.Ecology.WarOfAttrition

-- No pure strategy is an ESS, including the boundary `m = 0` and positive bids `m = 3`.
example : ∃ m' : ℝ, 0 ≤ m' ∧ m' ≠ 0 ∧ payoff 2 0 0 < payoff 2 m' 0 :=
  no_pure_ess 2 (by norm_num) 0 le_rfl

example : ∃ m' : ℝ, 0 ≤ m' ∧ m' ≠ 3 ∧ payoff 2 3 3 < payoff 2 m' 3 :=
  no_pure_ess 2 (by norm_num) 3 (by norm_num)

-- Every pure strategy earns `0` against the exponential persistence strategy.
example : payoffAgainst 1 0 (exponentialStrategy 1) = 0 :=
  payoffAgainst_exponential 1 zero_lt_one 0 le_rfl

example : payoffAgainst 2 5 (exponentialStrategy 2) = 0 :=
  payoffAgainst_exponential 2 (by norm_num) 5 (by norm_num)

-- Against a positive pure mutant `m`, `exponentialStrategy v` beats `payoff v m m = v / 2 - m`.
example : (-1 / 2 : ℝ) < payoffOf 1 (exponentialStrategy 1) 1 := by
  have h := stable_against_pure 1 zero_lt_one 1 zero_lt_one
  have hmm : payoff 1 1 1 = -1 / 2 := by
    simp [payoff]
    norm_num
  rwa [hmm] at h

example : (0 : ℝ) < payoffOf 2 (exponentialStrategy 2) 1 := by
  have h := stable_against_pure 2 (by norm_num) 1 zero_lt_one
  have hmm : payoff 2 1 1 = 0 := by simp [payoff]
  rwa [hmm] at h
