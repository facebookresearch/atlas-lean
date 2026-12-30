/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Signals

open MetaMathlibExt.Complexity.NPComplete.Kingdomino Reduction

/-- Once the four starters have played, two absent colors cannot start a new signal. -/
example (B : List PlacedCell) (p : Plays [] start B) (x y : ℕ) (h : Absent B x)
    (g : Absent B y) : ∀ u v, ¬CanPlace B (tile x y) u v :=
  (sealed_start p).impossible h g

/-- If `Sealed B` and `Fresh B 0` hold and both `wire 0 0 401` and `wire 1 0 401` are absent
from `B`, there is no play of `checks ((0, 1), 0)` from `B`. -/
example (B C : List PlacedCell) (p : Plays B (checks ((0, 1), 0)) C)
    (hb : Sealed B) (hf : Fresh B 0) (hu : Absent B (wire 0 0 401))
    (hv : Absent B (wire 1 0 401)) : False := by
  have h := separate (es := [(0, 1)]) (j := 0) (fun _ => 0) (D := C)
    (by simpa using p) hb hf (by simp [hu, hv])
  exact h (0, 1) (by simp) rfl
