/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal.BlockExchange

/-!
# Tests for the exchange of two blocks

The exchange of a block of one element with a block of two is a cycle of length three, which is
even; that of two blocks of one element is a transposition. The exchange with an empty block is
trivial.
-/

open Equiv.Perm MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

/- The exchange of the first `b` elements of `Fin (b + a)` with the last `a` ones. -/
private abbrev exchange (a b : ℕ) : Equiv.Perm (Fin (b + a)) :=
  finAddFlip.trans (finCongr (Nat.add_comm a b))

example : (List.ofFn (exchange 1 2)).map Fin.val = [1, 2, 0] := by decide

example : (List.ofFn (exchange 2 1)).map Fin.val = [2, 0, 1] := by decide

example : sign (exchange 1 2) = 1 := sign_blockExchange 1 2

example : sign (exchange 1 1) = -1 := sign_blockExchange 1 1

example : sign (exchange 3 3) = -1 := (sign_blockExchange 3 3).trans (by decide)

example (a : ℕ) : sign (exchange a 0) = 1 := by rw [sign_blockExchange, mul_zero, pow_zero]
