/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoLocalLucasOrdersAtMersenneTwentyThree

import Mathlib

example : orderOf (⟨2, 1⟩ : QuadraticAlgebra (ZMod 8388607) 3 0) = 4105086 := by
  exact MetaMathlibExt.two_local_lucas_orders_at_mersenne_twenty_three.2.2.2.2.2.2.2.2.2.1
