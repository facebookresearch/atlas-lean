/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.TwoLift

open SimpleGraph

private abbrev edge := (⊤ : SimpleGraph (Fin 2))

private instance (s : edge.EdgeLabeling Bool) : DecidableRel s.twoLift.Adj :=
  fun x y => decidable_of_iff' _ (s.twoLift_adj x y)

-- The all-positive signing joins equal layers: two disjoint copies of the edge.
private def positive : edge.EdgeLabeling Bool := fun _ => false

example : positive.twoLift.Adj (0, false) (1, false) := by decide
example : positive.twoLift.Adj (0, true) (1, true) := by decide
example : ¬positive.twoLift.Adj (0, false) (1, true) := by decide

-- The all-negative signing joins opposite layers: the double cover.
private def negative : edge.EdgeLabeling Bool := fun _ => true

example : negative.twoLift.Adj (0, false) (1, true) := by decide
example : negative.twoLift.Adj (0, true) (1, false) := by decide
example : ¬negative.twoLift.Adj (0, false) (1, false) := by decide

-- No vertex is joined to the other copy of itself.
example (s : edge.EdgeLabeling Bool) (v : Fin 2) : ¬s.twoLift.Adj (v, false) (v, true) :=
  fun ⟨h, _⟩ => h.ne rfl
