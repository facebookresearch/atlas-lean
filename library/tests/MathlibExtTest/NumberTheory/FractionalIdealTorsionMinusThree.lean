/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FractionalIdealTorsionMinusThree

open MetaMathlibExt

example : let A := Zsqrtd (-3); let K := FractionRing A
    ∃ I : FractionalIdeal (nonZeroDivisors A) K, I≠1 ∧ I^3=1 := by
  obtain ⟨x,_,hn,hc,_⟩ := minus_three_fractional_ideal_order_three
  exact ⟨_,fun h ↦ hn h.le,hc⟩
