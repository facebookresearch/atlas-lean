/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianTotientsAtEqualNormTwentyFive

open MetaMathlibExt

example : Nat.card (GaussianInt ⧸ Ideal.span {(5 : GaussianInt)})ˣ <
    Nat.card (GaussianInt ⧸ Ideal.span {(⟨3,4⟩ : GaussianInt)})ˣ := by
  obtain ⟨_,_,_,_,h,k⟩ := gaussian_totients_at_equal_norm_twenty_five
  rw [h,k]; decide

-- Both exact unit counts: twenty modulo 3+4i and sixteen modulo 5.
example : Nat.card (GaussianInt ⧸ Ideal.span {(⟨3,4⟩ : GaussianInt)})ˣ = 20 ∧
    Nat.card (GaussianInt ⧸ Ideal.span {(5 : GaussianInt)})ˣ = 16 :=
  gaussian_totients_at_equal_norm_twenty_five.2.2.2.2
