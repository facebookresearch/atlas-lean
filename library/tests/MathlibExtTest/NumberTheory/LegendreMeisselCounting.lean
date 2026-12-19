/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LegendreMeisselCounting

import Mathlib.Tactic.NormNum.NatSqrt

open MetaMathlibExt

example : legendreSiftedCount 100 6 = legendreSiftedCount 100 7 + legendreSiftedCount 14 6 :=
  legendre_sifted_step 100 7 (by decide)

-- The prime at the square-root endpoint belongs in the correction (7²=49).
example : legendreSiftedCount 49 3 = 1 + ((49 : ℕ).primeCounting - (3 : ℕ).primeCounting) +
    ∑ p ∈ (7 : ℕ).primesLE \ (3 : ℕ).primesLE, ((49/p).primeCounting - (p-1).primeCounting) := by
  have h := meissel_semiprime_correction (x := 49) (y := 3) (by decide) (by decide) (by decide)
  rwa [show Nat.sqrt 49 = 7 by norm_num] at h
