/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Translate

open MathlibExt.GraphTheory.CayleyReturn

-- No commutativity is needed, and the order of the factors matters.
example {G : Type*} [Group G] [DecidableEq G] (A : Finset G) (n : ℕ) (g l : G) (f : G → ℝ) :
    smooth A (shift g (shift l f) - f) n = shift (g * l) (smooth A f n) - smooth A f n := by
  rw [smooth_sub, smooth_shift, smooth_shift]
  funext x
  simp [shift, mul_assoc]
