/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.StationaryCount

open MetaMathlibExt.Kloosterman Finset

example (y : ZMod 12) : #{x : ZMod 12 | (4 : ZMod 12) * (x - y) = 0} ≤ 4 := by
  simpa only [Nat.cast_ofNat] using card_translation_kernel (h := 4) (by decide) y

example (a : ZMod (2 ^ 6)) : (stationary a 1 (2 ^ 3)).card ≤ 32 := by
  simpa using card_stationary (p := 2) (d := 6) a 1 isUnit_one (k := 3) (by decide)

example (a : ZMod (3 ^ 4)) : (stationary a 1 (3 ^ 2)).card ≤ 18 := by
  simpa using card_stationary (p := 3) (d := 4) a 1 isUnit_one (k := 2) (by decide)
