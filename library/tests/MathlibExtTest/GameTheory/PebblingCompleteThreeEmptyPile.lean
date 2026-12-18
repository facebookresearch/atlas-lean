/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PebblingCompleteThree
import MathlibExt.GameTheory.PebblingCompleteThreeEmptyPile

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- At the smallest admissible k, the opening pile of nine exceeds Lemma 9's bound of eight.
example : ¬ (∀ i : Fin 3, (![9, 2, 0] : Fin 3 → ℕ) i ≤ 4 * 2 - 1 + 1) := by decide

example : ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) 2) ![9, 2, 0] :=
  pebbling_completeThree_isN_of_zero 2 1 9 2 (by decide) (by decide) (by decide) (by decide)
    (Equiv.refl _)

-- Swap the donor and the empty vertex, leaving the saturated second pile in place.
example : ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) 2) ![0, 2, 9] := by
  have h : (![9, 2, 0] : Fin 3 → ℕ) ∘ Equiv.swap 0 2 = ![0, 2, 9] := by decide
  rw [← h]
  exact pebbling_completeThree_isN_of_zero 2 1 9 2 (by decide) (by decide) (by decide)
    (by decide) (Equiv.swap 0 2)

-- At the upper endpoint ℓ = k - 1 the second pile can be empty as well.
example : ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) 3) ![15, 0, 0] :=
  pebbling_completeThree_isN_of_zero 3 2 15 0 (by decide) (by decide) (by decide) (by decide)
    (Equiv.refl _)

-- For unequal small piles, the two reply classes differ even up to reordering.
-- From (10,1,0) the chosen move leads to (7,1,2); the only legal replies go to (4,3,2) or (4,1,4).
example : ![7, 1, 2] ∈ pebblingMoves (⊤ : SimpleGraph (Fin 3)) 2 ![10, 1, 0] := by decide

example : pebblingMoves (⊤ : SimpleGraph (Fin 3)) 2 ![7, 1, 2] = {![4, 3, 2], ![4, 1, 4]} := by
  decide

-- An empty pile by itself does not imply N: this single-pile position has the wrong total.
example : IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) 2) ![7, 0, 0] :=
  pebbling_completeThree_isP_twoKAddThree 2 (by decide) (Equiv.refl _)
