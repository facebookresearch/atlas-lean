/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularSquareRootCounts

example : Nat.card {x : ZMod 32 // x ^ 2 = 9} = 4 :=
  (ZMod.card_sq_eq_odd_two_pow 2 9 (by decide)).trans (by decide)

example : Nat.card {x : ZMod 32 // x ^ 2 = 5} = 0 :=
  (ZMod.card_sq_eq_odd_two_pow 2 5 (by decide)).trans (by decide)

#print axioms ZMod.card_sq_eq_one_all
