/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.UnitEstimate

open MetaMathlibExt.Kloosterman

example (ψ : AddChar (ZMod (2 ^ 5)) ℂ) (hψ : Function.Injective ψ) (a : ZMod (2 ^ 5)) :
    ‖complete ψ a 1‖ ≤ 6 * Real.sqrt 32 := by
  have he := norm_complete_unit (p := 2) (d := 5) ψ hψ a 1 isUnit_one
  norm_num at he
  exact he

example (ψ : AddChar (ZMod (3 ^ 3)) ℂ) (hψ : Function.Injective ψ) (a : ZMod (3 ^ 3)) :
    ‖complete ψ a 1‖ ≤ 4 * Real.sqrt 27 := by
  have he := norm_complete_unit (p := 3) (d := 3) ψ hψ a 1 isUnit_one
  norm_num at he
  exact he
