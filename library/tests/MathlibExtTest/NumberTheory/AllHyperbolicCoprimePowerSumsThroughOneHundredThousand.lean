/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AllHyperbolicCoprimePowerSumsThroughOneHundredThousand

import Mathlib

open Finset MetaMathlibExt

open Classical in
example : ((Icc 1 100000).filter (fun a : ℕ ↦
    ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ a = b ^ e)).card = 366 :=
  all_hyperbolic_coprime_power_sums_through_one_hundred_thousand.2
