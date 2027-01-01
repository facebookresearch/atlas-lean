/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.SackinStarMinimum

/-!
# Tests for the star minimizing the Sackin index

The star with two leaves, the cherry, has Sackin index $2$; every rooted tree with three leaves has
Sackin index at least $3$; a rooted tree with four leaves and Sackin index $4$ is the star; and the
root of the star is adjacent to every other vertex.
-/

namespace DomainsTest.Biology.Phylogenetics.SackinStarMinimum

open WantedExt.Biology.SackinIndexWanted Domains.Biology.Phylogenetics.SackinStarMinimum

/- The cherry, the star with two leaves, has Sackin index `2`. -/
example : sackinIndex.1 (Quotient.mk rootedTreeSetoid (star 2 le_rfl)) = 2 :=
  (star_uniquely_minimizes_sackinIndex le_rfl).2.1

/- Every rooted tree with three leaves has Sackin index at least `3`. -/
example (T : RootedTreeRep) (hT : (leaves T).card = 3) :
    3 ≤ sackinIndex.1 (Quotient.mk rootedTreeSetoid T) := by
  have h := star_uniquely_minimizes_sackinIndex (show 2 ≤ 3 by omega)
  rw [← h.2.1]
  exact h.2.2.1 T hT

/- A rooted tree with four leaves and Sackin index `4` is the star: its index is minimal. -/
example (T : RootedTreeRep) (hT : (leaves T).card = 4)
    (hS : sackinIndex.1 (Quotient.mk rootedTreeSetoid T) = 4) :
    Quotient.mk rootedTreeSetoid T = Quotient.mk rootedTreeSetoid (star 4 (by omega)) := by
  have h := star_uniquely_minimizes_sackinIndex (show 2 ≤ 4 by omega)
  refine h.2.2.2 T hT fun U hU => ?_
  rw [hS, ← h.2.1]
  exact h.2.2.1 U hU

/- The root of the star is adjacent to every other vertex. -/
example (v : Fin (star 3 (by omega)).vertexCount) (hv : v ≠ (star 3 (by omega)).root) :
    (star 3 (by omega)).graph.Adj (star 3 (by omega)).root v :=
  ((star_spec (show 2 ≤ 3 by omega)).2.1 _ v).2 ⟨hv.symm, Or.inl rfl⟩

end DomainsTest.Biology.Phylogenetics.SackinStarMinimum
