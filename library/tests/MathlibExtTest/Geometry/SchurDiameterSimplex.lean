/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SchurDiameterSimplex

/-! # Boundary cases of Schur's diameter-simplex bound -/

open MathlibExt.Geometry.SchurDiameterSimplexOWR12330Problem006Wanted
open Finset

-- In dimension one a simplex is a singleton; the metric condition is vacuous.
example (S : Finset (EuclideanSpace ℝ (Fin 1))) : unitSimplices S = S.powersetCard 1 := by
  classical
  ext A
  rw [unitSimplices, mem_filter, and_iff_left_iff_imp]
  intro h
  obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp h).2
  simp

-- Below the required simplex size there are no simplices, even with smaller diameter.
example {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (hs : S.card < d) :
    unitSimplices S = ∅ := by
  classical
  apply eq_empty_of_forall_notMem
  intro A h
  obtain ⟨hsub, he⟩ := mem_powersetCard.mp (mem_filter.mp h).1
  exact hs.not_ge (he.ge.trans (card_le_card hsub))

-- The least admissible size in dimension two, and the next size using an extra point.
example : ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = 3 ∧
    Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) = 1 ∧ (unitSimplices S).card = 3 :=
  (schurDiameterSimplexMax_holds 2 3 (by decide) (by decide)).1

example : ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = 4 ∧
    Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) = 1 ∧ (unitSimplices S).card = 4 :=
  (schurDiameterSimplexMax_holds 2 4 (by decide) (by decide)).1
