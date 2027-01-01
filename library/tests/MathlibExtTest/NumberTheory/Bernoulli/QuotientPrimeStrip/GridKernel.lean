/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.GridKernel

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset Real

example (x : ℝ) : energy 1 x = 1 := by
  simpa using grid_mass 1 x

example (x : ℝ) : energy 2 x + energy 2 (x - 1/2) = 4 := by
  have h := grid_mass 2 x
  norm_num [sum_range_succ] at h
  exact h

example (J : ℕ) : energy J (1/2) ≤ 4 := by
  convert energy_le J (δ := 1/2) (t := 1/2) (by norm_num) le_rfl (by norm_num) using 1
  norm_num
