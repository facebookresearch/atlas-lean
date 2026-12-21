/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BonseCube

example : (Nat.nth Prime 5) ^ 3 < ∏ i ∈ Finset.range 5, Nat.nth Prime i :=
  MetaMathlibExt.bonse_cube_lt_prod le_rfl

-- The assertion fails for the first four primes, immediately below the cutoff.
example : ¬ (11 : ℕ) ^ 3 < 2 * 3 * 5 * 7 := by decide
