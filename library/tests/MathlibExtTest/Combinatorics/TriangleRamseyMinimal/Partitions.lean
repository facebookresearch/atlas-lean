/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleRamseyMinimal.Partitions
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

-- One high neighborhood. Any two different centers have no common neighbors.
private def neighbors (z : Fin 8) : Finset (Fin 8) :=
  if z = 0 then {1, 2, 3} else ∅

example : ∃ X ⊆ (Finset.univ : Finset (Fin 8)), ∃ Y ⊆ (Finset.univ : Finset (Fin 8)),
    X.card = 2 ∧ Y.card = 2 ∧ Disjoint X Y ∧ Active neighbors 2 X Y := by
  apply exists_active (g := 3) (H := 5) (t := 0)
  · intro z
    unfold neighbors
    split <;> decide
  · intro i j hij
    unfold neighbors
    split <;> split <;> first | decide | grind
  all_goals norm_num

-- The two blocks split a large neighborhood, so the cut is inactive.
example : ¬ Active neighbors 1 {1} {2, 3} := by
  intro h
  have he : (({2, 3} : Finset (Fin 8)) ∩ neighbors 0).card ≤ 1 :=
    (h 0).1 (by decide)
  exact (by decide : ¬ (({2, 3} : Finset (Fin 8)) ∩ neighbors 0).card ≤ 1) he

example : (crossing ({1, 2} : Finset (Fin 8)) {3, 4}).card = 4 := by
  rw [card_crossing (by decide)]
  decide

end MathlibExt.Combinatorics.TriangleRamseyMinimal
