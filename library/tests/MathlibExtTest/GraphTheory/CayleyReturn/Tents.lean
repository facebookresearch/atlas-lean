/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Tents

open MathlibExt.GraphTheory.CayleyReturn
open scoped Pointwise

-- The first tent is exactly the indicator of the step set.
example {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (x : G) :
    tent S 1 x = if x ∈ S then 1 else 0 := by
  rw [tent, Finset.sum_range_one]
  simp
