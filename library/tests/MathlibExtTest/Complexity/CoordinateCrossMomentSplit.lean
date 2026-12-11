/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CoordinateCrossMomentSplit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I J : Type*} [Fintype I] [Fintype J] (p : I → ℝ) (q : J → ℝ)
    (hq : ∑ j, q j = 1) (f g : I → J → ℝ) :
    (∑ i, p i*∑ j, q j*((∑ t,q t*f i t)*(g i j-∑ t,q t*g i t)))=0 :=
  (coordinate_cross_moment_split p q hq f g).2.1
