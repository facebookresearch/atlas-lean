/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.PrimeEstimate

/-! # Tests of the complete prime estimate -/

open MetaMathlibExt.Kloosterman

variable (ψ : AddChar (ZMod 3) ℂ) (hψ : Function.Injective ψ)

include hψ

example : ‖complete ψ 1 2‖ ≤ 2 * Real.sqrt 3 := by
  simpa using norm_complete_prime ψ 1 2 hψ (.inl one_ne_zero)

example : ‖complete ψ 0 1‖ ≤ 2 * Real.sqrt 3 := by
  simpa using norm_complete_prime ψ 0 1 hψ (.inr one_ne_zero)

omit hψ in
example (χ : AddChar (ZMod 8) ℂ) : complete χ 2 1 = complete χ 1 2 :=
  complete_swap χ _ _
