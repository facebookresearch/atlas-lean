/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.PrimeMoments
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.GapCover

example : 3 ∉ gapPrimes 3 7 ∧ 7 ∈ gapPrimes 3 7 := by
  norm_num [mem_gapPrimes]

example : primeExp 1 = 1 := by simp [primeExp]

example : (primorial 3).totient / (primorial 3 : ℝ) = 1 / 3 := by
  rw [← density_eq_totient_div_primorial, Nat.SquareInterval.density,
    show Nat.primesLE 3 = {2, 3} by decide]
  norm_num

example : 1 / 3 ≤ 1 / primeExp 3 := by
  have h := unitDensity_le 3
  rw [Nat.SquareInterval.density, show Nat.primesLE 3 = {2, 3} by decide] at h
  norm_num at h ⊢
  exact h
