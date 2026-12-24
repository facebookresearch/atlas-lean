/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeOrderOfTwoOddMediumCountLt

/-! # The medium-order prime count at the lower endpoint -/

open scoped Classical in
example :
    ((((Finset.Icc 1 ⌊(337 : ℝ)⌋₊).filter fun p : ℕ => p.Prime ∧ 2 < p ∧
        Odd (orderOf (2 : ZMod p)) ∧ (p : ℝ) ^ (2 / 5 : ℝ) < orderOf (2 : ZMod p) ∧
        (orderOf (2 : ZMod p) : ℝ) ≤ (p : ℝ) ^ (12 / 25 : ℝ)).card : ℕ) : ℝ) <
      754 / 100000 * (337 : ℝ) ^ (24 / 25 : ℝ) :=
  MetaMathlibExt.orderOfTwo_odd_medium_count_lt le_rfl
