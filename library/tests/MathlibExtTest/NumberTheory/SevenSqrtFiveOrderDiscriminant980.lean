/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SevenSqrtFiveOrderDiscriminant980

import Mathlib.Tactic.NormNum

open MetaMathlibExt NumberField
open scoped NumberField Matrix

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (ht : θ ^ 2 = 5) : Algebra.discr ℚ ![(1 : K), 7 * θ] = 14 ^ 2 * (discr K : ℚ) := by
  obtain ⟨D,E,_⟩ := seven_sqrt_five_order_discriminant_980 hK θ ht
  rw [D,E]; norm_num
