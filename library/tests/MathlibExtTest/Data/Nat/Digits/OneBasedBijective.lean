/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.Digits.OneBasedBijective

/-! # Decoding zero, a unary string and a string using the largest digit -/

open Nat

example (w : List (Fin 3)) (h : ofOneBasedDigits 3 w = 0) : w = [] :=
  (ofOneBasedDigits_bijective 3).injective h

example (w : List (Fin 1)) (h : ofOneBasedDigits 1 w = 3) : w = [0, 0, 0] :=
  (ofOneBasedDigits_bijective 1).injective (h.trans (by decide))

-- In base three the indices 3, 3, 1, 3 encode 102.
example (w : List (Fin 3)) (h : ofOneBasedDigits 3 w = 102) : w = [2, 2, 0, 2] :=
  (ofOneBasedDigits_bijective 3).injective (h.trans (by decide))

example : ∃! w, ofOneBasedDigits 1 w = 7 :=
  (ofOneBasedDigits_bijective 1).existsUnique 7
