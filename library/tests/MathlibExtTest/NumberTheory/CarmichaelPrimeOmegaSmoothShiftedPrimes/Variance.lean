/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.Variance
import Mathlib.Tactic

open Finset MetaMathlibExt.SmoothShiftedPrimes

-- A complete block has no variance. With the last point removed the variance is 1/2.
example : variance 2 2 (fun _ ↦ 1) = 0 := by
  have h : Ioc 0 2 = ({1, 2} : Finset ℕ) := by decide
  have u : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [variance_eq]
  simp only [mass, sum_filter, u, h, sum_insert (by decide : (0 : ZMod 2) ∉ ({1} : Finset _)),
    sum_singleton, sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset _))]
  simp only [show ((2 : ℕ) : ZMod 2) = 0 by decide, Nat.cast_one]
  norm_num

example : variance 2 1 (fun _ ↦ 1) = 1 / 2 := by
  have h : Ioc 0 1 = ({1} : Finset ℕ) := by decide
  have u : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [variance_eq]
  simp only [mass, sum_filter, u, h, sum_insert (by decide : (0 : ZMod 2) ∉ ({1} : Finset _)),
    sum_singleton]
  norm_num
