/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Enumerative.ParkingFunctionValleyPlateau

open MetaMathlibExt

set_option quotPrecheck false in
local notation "statEnc" n:max f:max => fun i : Fin (n - 1) =>
  compare (f ⟨i.val, by have := i.isLt; omega⟩) (f ⟨i.val + 1, by have := i.isLt; omega⟩)

private def singleValley : Fin 4 → Fin 4 := ![0, 3, 1, 2]

-- The theorem includes the case where b = c.
example : ¬ (∀ g : Fin 4 → Fin 4, IsParkingFunction 4 g →
    statEnc 4 g = statEnc 4 singleValley → g = singleValley) := by
  intro huniq
  have h := unique_statEnc_valley_plateau_eq_one 4 singleValley
    ((isParkingFunction_iff_card_filter_le _ _).2 (by decide +kernel)) huniq
    1 2 2 3 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 2 (by decide) (by decide)
  exact (by decide : (singleValley 2).val ≠ 0) h

private def doubleValley : Fin 5 → Fin 5 := ![0, 3, 1, 1, 2]

-- Lowering a two-element plateau preserves its internal tie.
example : ¬ (∀ g : Fin 5 → Fin 5, IsParkingFunction 5 g →
    statEnc 5 g = statEnc 5 doubleValley → g = doubleValley) := by
  intro huniq
  have h := unique_statEnc_valley_plateau_eq_one 5 doubleValley
    ((isParkingFunction_iff_card_filter_le _ _).2 (by decide +kernel)) huniq
    1 2 3 4 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 3 (by decide) (by decide)
  exact (by decide : (doubleValley 3).val ≠ 0) h

set_option quotPrecheck false in
local notation "IsAstarTstar" w:max =>
  ∃ k : ℕ, ∀ i, (i.val < k → w i = Ordering.lt) ∧ (k ≤ i.val → w i = Ordering.eq)

private def descendingPlateau : Fin 3 → Fin 3 := ![1, 1, 0]
private def sortedPlateau : Fin 3 → Fin 3 := ![0, 1, 1]

private theorem descendingPlateau_parks : IsParkingFunction 3 descendingPlateau :=
  (isParkingFunction_iff_card_filter_le _ _).2 (by decide +kernel)

private theorem descendingPlateau_unique (g : Fin 3 → Fin 3) (hg : IsParkingFunction 3 g)
    (henc : statEnc 3 g = statEnc 3 descendingPlateau) : g = descendingPlateau := by
  have h : ∀ u : Fin 3 → Fin 3,
      (∀ k : Fin 3, k.val + 1 ≤ (Finset.univ.filter fun i => u i ≤ k).card) →
      statEnc 3 u = statEnc 3 descendingPlateau → u = descendingPlateau := by
    decide +kernel
  exact h g ((isParkingFunction_iff_card_filter_le _ _).1 hg) henc

-- Compute the rearrangement and its ascent/tie split without the theorem under test.
example : Finset.univ.val.map sortedPlateau = Finset.univ.val.map descendingPlateau ∧
    statEnc 3 sortedPlateau = ![.lt, .eq] := by
  decide +kernel

-- An early tie is compatible with parking but not with uniqueness.
example : ∃ f g : Fin 3 → Fin 3, IsParkingFunction 3 f ∧ IsParkingFunction 3 g ∧
    f ≠ g ∧ statEnc 3 f = statEnc 3 g ∧ statEnc 3 f = ![.eq, .lt] := by
  refine ⟨![0, 0, 1], ![0, 0, 2], (isParkingFunction_iff_card_filter_le _ _).2 ?_,
    (isParkingFunction_iff_card_filter_le _ _).2 ?_, ?_, ?_, ?_⟩ <;> decide +kernel

example : IsAstarTstar (statEnc 3 sortedPlateau) :=
  unique_statEnc_sorted_form 3 descendingPlateau descendingPlateau_parks descendingPlateau_unique
    sortedPlateau (by decide +kernel) (by decide +kernel)

-- The empty function has neither ascents nor ties.
example : IsAstarTstar (statEnc 0 (id : Fin 0 → Fin 0)) := ⟨0, fun i => i.elim0⟩
