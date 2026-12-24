/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PebblingCompleteEvenThreshold

/-! Boundary cases for the all-N threshold on even complete graphs. -/

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

example : IsLeast (pebblingAllNTotals (⊤ : SimpleGraph (Fin 6)) 1) 13 :=
  isLeast_pebblingAllNTotals_complete_even 6 le_rfl ⟨3, rfl⟩

-- At seven pebbles on six vertices, a two and otherwise ones is losing, but a single
-- pile of seven is not.
example : IsP (pebblingGame (⊤ : SimpleGraph (Fin 6)) 1) ![1, 1, 2, 1, 1, 1] :=
  (pebbling_complete_isP_iff_of_sum_eq_succ le_rfl ⟨3, rfl⟩ _ (by decide)).2 (by decide)

example : ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 6)) 1) ![7, 0, 0, 0, 0, 0] := fun h =>
  absurd ((pebbling_complete_isP_iff_of_sum_eq_succ le_rfl ⟨3, rfl⟩ _ (by decide)).1 h)
    (by decide)

example : 12 ∉ pebblingAllNTotals (⊤ : SimpleGraph (Fin 6)) 1 := fun h =>
  absurd ((isLeast_pebblingAllNTotals_complete_even 6 le_rfl ⟨3, rfl⟩).2 h) (by decide)

example : ¬ IsP (pebblingGame (⊤ : SimpleGraph (Fin 8)) 1) ![8, 1, 1, 1, 1, 1, 1, 1] :=
  (isLeast_pebblingAllNTotals_complete_even 8 (by decide) ⟨4, rfl⟩).1 _ (by decide)
