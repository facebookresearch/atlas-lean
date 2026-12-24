/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoPowerOrderIndicesInTheSplittingFieldOfXCubedMinusFive

open MetaMathlibExt NumberField Polynomial
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (x w y : 𝓞 K) (A : x ^ 3 = 5)
    (W : w ^ 2 + w + 1 = 0) (Y : (2 - x) * y = w - 1)
    (e : Module.Basis (Fin 6) ℤ (𝓞 K)) (E : ⇑e = ![1, x, x ^ 2, y, x * y, x ^ 2 * y]) :
    (Algebra.adjoin ℤ {y}).toSubring.toAddSubgroup.index = 16 := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ :=
    two_power_order_indices_in_the_splitting_field_of_x_cubed_minus_five x w y A W Y e E
  exact h
