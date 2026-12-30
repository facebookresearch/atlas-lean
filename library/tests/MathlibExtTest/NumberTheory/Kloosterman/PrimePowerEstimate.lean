/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.PrimePowerEstimate

open MetaMathlibExt.Kloosterman

example (ψ : AddChar (ZMod (3 ^ 3)) ℂ) (hψ : Function.Injective ψ) :
    ‖complete ψ 6 12‖ ≤ 4 * Real.sqrt 27 * Real.sqrt 3 := by
  have he := norm_complete_prime_pow (p := 3) 3 ψ hψ 6 12
  norm_num at he
  exact he

example (ψ : AddChar (ZMod (2 ^ 0)) ℂ) (hψ : Function.Injective ψ) :
    ‖complete ψ 0 0‖ ≤ 1 := by
  simpa using norm_complete_prime_pow (p := 2) 0 ψ hψ 0 0
