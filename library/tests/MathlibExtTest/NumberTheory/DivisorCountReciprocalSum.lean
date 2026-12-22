/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorCountReciprocalSum

/-! # Tests for counting divisors from a prescribed set -/

open MathlibExt.NumberTheory.DivisorCountReciprocalSumErdosProblem444Wanted

example (A : Set ℕ) : divisorCountIn A 0 = 0 := by simp [divisorCountIn]

example : divisorCountIn ({2, 3} : Set ℕ) 6 = 2 := by
  have h : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  norm_num [divisorCountIn, h, Finset.filter_insert]

example : maxDivisorCountBeatsReciprocalSumPowers := maxDivisorCountBeatsReciprocalSumPowers_holds
