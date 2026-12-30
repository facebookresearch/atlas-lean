/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwo.Spine
import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Guarded
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fintype.Powerset

/-!
# Tests for guarded joins

In a star with an unguarded centre, only the bound on degrees can fail. Four leaves split into two
pairs, so every guarded join has a layout. Five leaves do not, so a guarded join with enough copies
has none.
-/

namespace CSLibExtTest.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Guarded

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo
open MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

private abbrev low : SimpleGraph (Fin 5) := .fromRel fun v w => v = 0 ∧ w ≤ 2

private abbrev high : SimpleGraph (Fin 5) := .fromRel fun v w => v = 0 ∧ 2 < w

-- The centre has rank one and the leaves have rank zero.
private theorem caterpillar {H : SimpleGraph (Fin 5)}
    (h : ∀ v w, H.Adj v w → (v = 0 ∧ w ≠ 0) ∨ (v ≠ 0 ∧ w = 0)) : IsCaterpillarForest H := by
  refine SpineRanks.isCaterpillarForest (r := fun v => if v = 0 then 1 else 0) ⟨?_, ?_, ?_⟩
  · intro v w hvw
    rcases h v w hvw with ⟨hv, hw⟩ | ⟨hv, hw⟩ <;> simp [hv, hw]
  · intro u v w _ _ hv hw
    by_cases h₁ : v = 0 <;> by_cases h₂ : w = 0 <;> simp_all
  · intro u v w _ _ hv _ huv
    by_cases h₁ : u = 0 <;> by_cases h₂ : v = 0 <;> simp_all

private theorem admissible_star : Admissible (starGraph (0 : Fin 5)) (· ≠ 0) := by
  refine ⟨low, high, ?_, disjoint_left.mpr (by decide), caterpillar (by decide),
    caterpillar (by decide), by decide +kernel⟩
  ext v w
  revert v w
  decide

example (k : ℕ) : IsWeakRectangleVisibilityGraph
    (guardedJoin (starGraph (0 : Fin 5)) (· ≠ 0) k) :=
  weak_of_admissible _ _ (by decide) admissible_star k

example : ¬ IsWeakRectangleVisibilityGraph
    (guardedJoin (starGraph (0 : Fin 6)) (· ≠ 0) 53) := fun h => by
  classical
  obtain ⟨H₁, H₂, hsup, -, -, -, hdeg⟩ :=
    admissible_of_weak _ _ (by decide) (by decide) (by decide +kernel) 53 le_rfl h
  have h₁ := (hdeg 0 (by decide) (Finset.univ.filter (H₁.Adj 0))).1 (by simp)
  have h₂ := (hdeg 0 (by decide) (Finset.univ.filter (H₂.Adj 0))).2 (by simp)
  have h₃ : ({1, 2, 3, 4, 5} : Finset (Fin 6)) ⊆
      Finset.univ.filter (H₁.Adj 0) ∪ Finset.univ.filter (H₂.Adj 0) := fun w hw => by
    have h₄ : (H₁ ⊔ H₂).Adj 0 w := by
      rw [hsup]
      revert w
      decide
    simpa using h₄
  have h₅ := (Finset.card_le_card h₃).trans (Finset.card_union_le _ _)
  have h₆ : ({1, 2, 3, 4, 5} : Finset (Fin 6)).card = 5 := by decide
  omega

end CSLibExtTest.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Guarded
