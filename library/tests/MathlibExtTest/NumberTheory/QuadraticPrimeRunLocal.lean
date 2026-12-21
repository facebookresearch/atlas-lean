/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticPrimeRunLocal
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

example (p : ℕ) (hp : p.Prime) (h : p < 41) (x : ZMod p) : x^2+x+41 ≠ 0 := by
  apply (Nat.quadratic_prime_run_iff_small_prime_root_free 41 (by decide)).mp _ p hp h x
  intro k hk; change k ≤ 39 at hk; interval_cases k <;> norm_num
