/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceBilinear

/-!
# A singleton and an empty long interval
-/

open MathlibExt.Combinatorics.PrimeWalk Finset

example (s : ℝ) (z : ℂ) (a b : ℕ → ℝ) :
    bilinear s z a b {1} {1} = a 1 * (b 1 * z) := by
  simp [bilinear, rho]

example (s : ℝ) (z : ℂ) (a b : ℕ → ℝ) (J : Finset ℕ) :
    bilinear s z a b (range 2) J =
      bilinear s z a b (range 2) J + bilinear s z a b (Ico 3 2) J := by
  exact bilinear_split s z a b J 2 3
