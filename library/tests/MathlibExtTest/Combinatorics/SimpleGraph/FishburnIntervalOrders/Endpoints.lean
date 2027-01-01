/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.FishburnIntervalOrders.Endpoints
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.VecNotation

namespace FishburnIntervalOrdersTest
open SimpleGraph SimpleGraph.FishburnIntervalOrders Finset

-- The labels are not sorted by endpoints. Down-sets of sizes 0, 1 and 3
-- give levels 0, 1 and 2, not 0, 1 and 3. Touching intervals are incomparable.
private def lo : Fin 5 → ℕ := ![0, 0, 1, 2, 1]
private def hi : Fin 5 → ℕ := ![0, 1, 2, 2, 1]
private def pos (x y : Fin 5) := hi x < lo y
private instance : DecidableRel pos := fun x y => inferInstanceAs (Decidable (hi x < lo y))
private instance : IsStrictOrder (Fin 5) pos where
  irrefl := by decide +kernel
  trans := by decide +kernel
example : levels pos = {∅, {0}, {0, 1, 4}} := by decide +kernel
example : List.ofFn (left pos) = [0, 0, 1, 2, 1] ∧
    List.ofFn (right pos) = [0, 1, 2, 2, 1] := by decide +kernel
example : (endpoints? pos).isSome ∧ ¬pos 1 2 ∧ pos 0 2 := by decide +kernel
example : ∀ l h : Fin 5 → ℕ, Represents pos l h → (∀ v, h v < 3) →
    l = left pos ∧ h = right pos := by
  intro l h rep bound
  exact canonical_unique pos rep (by simpa [show (levels pos).card = 3 by decide] using bound)

-- Two independent chains; and a different kind of bad input, not a partial order.
private abbrev twos (x y : Fin 4) := (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3)
example : forbidden twos = {(0, 1, 2, 3), (2, 3, 0, 1)} := by decide +kernel
example : (endpoints? twos).isNone ∧ (endpoints? (fun x y : Fin 1 => x = y)).isNone := by
  decide +kernel

private abbrev missingTrans (x y : Fin 3) := x.val + 1 = y.val
example : forbidden missingTrans = ∅ ∧ (endpoints? missingTrans).isNone := by decide +kernel

end FishburnIntervalOrdersTest
