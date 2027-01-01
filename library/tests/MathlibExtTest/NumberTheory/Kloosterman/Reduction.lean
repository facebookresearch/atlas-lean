/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.Reduction

open MetaMathlibExt.Kloosterman

example (ψ : AddChar (ZMod (3 ^ 3)) ℂ) (hψ : Function.Injective ψ) :
    ∃ χ : AddChar (ZMod (3 ^ 2)) ℂ, Function.Injective χ ∧
      complete ψ 6 12 = 3 * complete χ 2 4 := by
  have he := complete_reduce (p := 3) (d := 2) ψ hψ 2 4
  norm_num at he
  exact he
