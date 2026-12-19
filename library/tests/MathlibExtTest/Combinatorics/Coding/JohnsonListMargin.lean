/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.JohnsonListMargin
import Mathlib.Tactic

namespace JohnsonListMarginTest

open Finset MathlibExt.Combinatorics.Coding.ListDecoding

-- Six agreements suffice for a ten-word list at n=10, d=7: the exact integer test works
-- even though six is strictly less than one plus √30.
example {A : Type*} [DecidableEq A] (C : Finset (Fin 10 → A))
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 7 ≤ hammingDist x y) : IsListDecodable C 4 10 := by
  exact list_of_integer_margin C (by decide : 7 ≤ 10) (by decide : 4 ≤ 10)
    (by decide : 0 < 1) h (by decide) (by decide)

private def C : Finset (Fin 6 → Fin 3) := univ.image fun a ↦ fun _ ↦ a
private def y : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

-- The alphabet has three symbols, every distinct codeword differs everywhere, and the
-- list at margin two has size exactly 6/2. Decreasing the radius by one empties this list.
example : C.card = 3 ∧ (C.filter fun w ↦ hammingDist y w ≤ 4).card = 3 ∧
    (C.filter fun w ↦ hammingDist y w ≤ 3).card = 0 := by decide +kernel

example : IsListDecodable C 4 3 := by
  have h : ∀ x ∈ C, ∀ z ∈ C, x ≠ z → 6 ≤ hammingDist x z := by decide +kernel
  apply list_of_sqrt_margin C (d := 6) (h := 2) (by decide) (by decide) h
  norm_num

end JohnsonListMarginTest
