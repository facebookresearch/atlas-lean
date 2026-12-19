/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CoprimePowerProductsComplete
import Mathlib.Order.Filter.AtTopBot.Basic

open MathlibExt.NumberTheory.CoprimePowerProductsCompleteErdosProblem246Wanted

-- Neither base needs to be prime, and one threshold works for every later n.
example : ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset ℕ,
    (∀ s ∈ S, ∃ k l : ℕ, s = 4 ^ k * 9 ^ l) ∧ ∑ s ∈ S, s = n :=
  Filter.eventually_atTop.mp
    (coprimePowerProductsComplete_holds 4 9 (by decide) (by decide) (by decide))
