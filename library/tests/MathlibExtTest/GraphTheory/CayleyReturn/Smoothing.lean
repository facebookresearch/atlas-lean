/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Smoothing

open MathlibExt.GraphTheory.CayleyReturn
open scoped Pointwise

-- Squaring the singleton averaging set leaves the operator unchanged.
example {G : Type*} [Group G] [DecidableEq G] (f : G → ℝ) (n : ℕ) :
    smooth (1 : Finset G) f n = f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [smooth, ih, one_pow]
    change (∑ y ∈ ({1} : Finset G), f (x * y)) / (({1} : Finset G).card : ℝ) = f x
    simp
