/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeAdicConductorOfTheCubeRootOfTwentyEight

open MetaMathlibExt Polynomial

example : let Z := ℤ_[3]; let S := QuadraticAlgebra Z (-1) (-1)
    ∃ f : AdjoinRoot (X^3-28 : Z[X]) →ₐ[Z] Z × S, f.range.toSubring.toAddSubgroup.index=3 := by
  obtain ⟨_,_,_,f,_,_,_,_,_,_,_,H,_⟩ :=
    the_conductor_gluing_in_the_three_adic_power_order_of_the_cube_root_of_twenty_eight
  exact ⟨f,H⟩
