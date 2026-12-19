/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RamifiedDyadicSqrtTwoFourAbsoluteValues

import Mathlib.Tactic.NormNum

open MetaMathlibExt

example {K : Type*} [NormedField K] [NormedAlgebra ℚ_[2] K] [IsUltrametricDist K]
    (hK : Module.finrank ℚ_[2] K = 2) (t : K) (ht : t ^ 2 = 2) :
    ‖4 + 2 * t‖ ^ 2 < ‖2 + t‖ ^ 2 := by
  obtain ⟨_,a,_,b⟩ := ramified_dyadic_sqrt_two_four_absolute_values hK t ht
  rw [a,b]; norm_num
