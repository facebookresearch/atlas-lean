/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.ShiftParameters
import Mathlib.Tactic

open MathlibExt.NumberTheory.GapCover Filter

example : offsets 3 3 2 = 12 := by decide

example : Function.Injective (fun j => (offsets 3 3 j : ZMod 5)) :=
  offsets_distinct (by decide) (by decide) le_rfl

example : ∀ᶠ w : ℕ in atTop, ShiftData (fun p : gapPrimes w (2 * w + 2) => p.val)
    (2 * w + 2) (offsets w 2) := by
  filter_upwards [eventually_shiftData (k := 2) (by decide)] with w hw
  exact hw _ (by omega)
