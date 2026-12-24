/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoArrivalParkingStability
import Mathlib.Tactic

open Finset

-- Enumerate the two ordered home choices, then actually place the second arrival
-- on its clockwise fallback in the event of a collision.
private def occupied (w : Fin 3 → ℕ) (i : Fin 3) := ∑ j : Fin 3,∑ k : Fin 3,
  if i=j ∨ i=(if j=k then j+1 else k) then w j*w k else 0

example :
    let p : Fin 3 → ℕ := ![5,0,0]; let q : Fin 3 → ℕ := ![4,1,0]
    (∀ i,occupied p i=(![25,25,0] : Fin 3 → ℕ) i) ∧
      (∀ i,occupied q i=(![24,25,1] : Fin 3 → ℕ) i) := by decide
