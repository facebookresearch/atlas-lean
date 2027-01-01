/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.MinimalBinary

/-!
# Minimal binary coding tests
-/

open Cslib.InformationRetrieval.MinBinary

/-- A one-symbol alphabet consumes nothing, even on a nonempty stream. -/
example (s : List Bool) : decodeOne 1 s = some (0, s) := by
  change decodeOne 1 ([] ++ s) = _
  rw [← encode_one 0]
  exact decodeOne_encode_append 1 0 s

/-- The short and long codewords for a three-symbol alphabet, in residue order. -/
example : encode 3 0 = [false] ∧ encode 3 1 = [true, false] ∧ encode 3 2 = [true, true] :=
  by decide

/-- Neither an incomplete initial prefix nor a missing extension bit suffices. -/
example : decodeOne 4 [false] = none ∧ decodeOne 3 [true] = none := by decide

/-- A short word leaves the next bit unread. A long word consumes its extension bit. -/
example : decodeOne 3 [false, true] = some (0, [true]) ∧
    decodeOne 3 [true, false, true] = some (1, [true]) := by decide

/-- The power-of-two case keeps leading zeros and does not read a third bit. -/
example : encode 4 1 = [false, true] ∧ decodeOne 4 [false, true] = some (1, []) := by decide
