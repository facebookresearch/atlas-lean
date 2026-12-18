/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PenultsOfTak.DualPenultBound

namespace MetaMathlibExt

-- On the five-by-five board the bound is twelve empty cells: every penult
-- has at least thirteen tokens.
example (S : Finset (Fin 5 × Fin 5)) (hS : placementPenult (ticEnded 5) S) :
    13 ≤ S.card := by
  have hbound := impartialTic_dual_penult_card_le (n := 5) (le_refl 5) hS
  have hcard : (Finset.univ \ S).card = 25 - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    simp
  omega

-- In general, a penult on an `n × n` board with `n ≥ 5` has at least
-- `n ^ 2 - 4 * (n - 2)` tokens.
example {n : ℕ} (hn : 5 ≤ n) (S : Finset (Fin n × Fin n))
    (hS : placementPenult (ticEnded n) S) : n ^ 2 - 4 * (n - 2) ≤ S.card := by
  have hbound := impartialTic_dual_penult_card_le hn hS
  have hcard : (Finset.univ \ S).card = n ^ 2 - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    simp [sq]
  omega

-- The seven-by-seven A₃/B₄ block board has three rows of degree two in the first block,
-- and degrees 3, 2, 2, 2 in the second. Its fifteen holes can be counted directly.
private def blockBoard : Finset (Fin 7 × Fin 7) := Finset.univ \
  {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 0),
    (3, 4), (3, 5), (3, 6), (4, 3), (5, 3), (6, 3), (4, 4), (5, 5), (6, 6)}

example : (Finset.univ \ blockBoard).card = 15 := by decide

example : placementPenult (ticEnded 7) blockBoard := by
  apply (impartialTic_penult_iff_hole_counts (by decide) _).2
  decide

-- D₇,₁₃ uses a seven-hole core and two strips of four holes each.
private def stripBoard : Finset (Fin 7 × Fin 7) := Finset.univ \
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, 2), (2, 3), (3, 2),
    (3, 5), (3, 6), (4, 5), (4, 6), (5, 3), (5, 4), (6, 3), (6, 4)}

example : (Finset.univ \ stripBoard).card = 15 := by decide

example : placementPenult (ticEnded 7) stripBoard := by
  apply (impartialTic_penult_iff_hole_counts (by decide) _).2
  decide

-- The same criterion rejects a board in which a hole belongs to two degree-three lines.
example : ¬ placementPenult (ticEnded 3)
    ((∅ : Finset (Fin 3 × Fin 3))) := by
  rw [impartialTic_penult_iff_hole_counts (by decide)]
  decide

example : ∃ S : Finset (Fin 5 × Fin 5), placementPenult (ticEnded 5) S ∧
    (Finset.univ \ S).card = 11 :=
  impartialTic_exists_dual_penult_card (by decide) (by decide) (by decide)

end MetaMathlibExt
