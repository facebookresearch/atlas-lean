/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.FishburnIntervalOrders
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.VecNotation

namespace FishburnIntervalOrdersTest
open SimpleGraph SimpleGraph.FishburnIntervalOrders Finset

-- The claw has six transitive orientations of its complement. In this one the
-- leaf intervals are the three points; the center is the entire interval [0,2].
private abbrev claw := starGraph (0 : Fin 4)
private instance : DecidableRel claw.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (x = 0 ∨ y = 0)))
private abbrev oriented := direction claw (pairs claw)
example : (masks claw).card = 6 ∧ recognize claw = true := by decide +kernel
example : List.ofFn (fun v => (left oriented v, right oriented v)) =
    [(0, 2), (0, 0), (1, 1), (2, 2)] := by decide +kernel
example : IntervalPathCover.Model claw (left oriented) (right oriented) :=
  model_of_mask (by decide +kernel) (by decide +kernel)

-- Two independent rejection reasons. C₄ has four valid complement orientations
-- but an induced square. C₅ has no induced square but no transitive complement.
example : (masks (cycleGraph 4)).card = 4 ∧ (squares (cycleGraph 4)).card = 8 ∧
    recognize (cycleGraph 4) = false := by decide +kernel
example : squares (cycleGraph 5) = ∅ ∧ masks (cycleGraph 5) = ∅ ∧
    recognize (cycleGraph 5) = false := by decide +kernel
example : ¬IsInterval (cycleGraph 4) := fun ok =>
  (by decide +kernel : recognize (cycleGraph 4) ≠ true) ((recognize_iff _).mpr ok)
example : recognize (⊥ : SimpleGraph (Fin 0)) = true := by decide +kernel

end FishburnIntervalOrdersTest
