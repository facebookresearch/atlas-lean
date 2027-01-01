/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Coverage

/-!
# Overlapping address and slot tests
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Lanes

private def slot (a : Share) (c : ℤ := 20) : Stamp := ⟨⟨(113, c), .north⟩, a⟩

example : (scan [slot (.first (.five 0)), slot (.first (.five 1))]).good = true := by
  decide +kernel

example : (scan [slot (.first (.five 0)), slot (.first (.four 1))]).good = false := by
  decide +kernel

example : (scan [slot (.first (.four 0)), slot (.first (.four 0))]).good = false := by
  decide +kernel

example : Compatible (↑[slot (.last .pin), slot (.pass .straight) 21] : Multiset Stamp) :=
  (scan_ok _).2 (by decide +kernel)
