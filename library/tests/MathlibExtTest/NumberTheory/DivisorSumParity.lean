/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorSumParity

open MetaMathlibExt ArithmeticFunction

example : Odd (sigma 5 18) :=
  (odd_sigma_iff_square_or_twice_square 18 5 (by decide) (by decide)).mpr (Or.inr ⟨3, rfl⟩)
