/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.SpatiotemporalPairMarkers
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Constructions

/-! # Tests for pair markers in topological temporal models

The range marker `none` holds at the times `0, 1, 2`. The pair markers `some 0` and `some 1` hold
exactly at the times `0` and `1`, so the hypotheses hold with `N = 2` and select the sequence `0, 1`.
-/

namespace Cslib.Modal.Spatiotemporal.PairMarkerTests

private def model : Model (Option (Fin 2)) ℕ Unit where
  flow := Flow.ofLinearOrder ℕ
  nonemptySpace := ⟨()⟩
  valuation
    | none, t => {_x | t ≤ 2}
    | some i, t => {_x | t = i.val}

private lemma satisfies_range (t : ℕ) : model.satisfies (.everywhere (.atom none)) t ↔ t ≤ 2 := by
  rw [Model.satisfies_everywhere_iff]
  exact ⟨fun h => h (), fun h _ => h⟩

private lemma satisfies_pair (i : Fin 2) (t : ℕ) :
    model.satisfies (.everywhere (.atom (some i))) t ↔ t = i.val := by
  rw [Model.satisfies_everywhere_iff]
  exact ⟨fun h => h (), fun h _ => h⟩

private lemma existsUnique_sequence :
    ∃! i : Fin 2 → Fin 2, ∀ j : Fin 2, model.satisfies (.everywhere (.atom (some (i j)))) j := by
  refine (existsUnique_pairIndexSequence model rfl (by omega) none some
    (Option.some_injective _) (by simp) ?_ ?_ 2 (by omega) ((satisfies_range 2).2 le_rfl)).2
  · refine ⟨(satisfies_range 0).2 (by omega), ⟨3, by change 0 < 3; omega, ?_⟩, ?_⟩
    · exact fun h => absurd ((satisfies_range 3).1 h) (by omega)
    · rintro s - ⟨hs, h⟩
      refine h fun t ht h' => hs ((satisfies_range s).2 ?_)
      have ht' : s < t := ht
      have := (satisfies_range t).1 h'
      omega
  · have htruth (t : ℕ) : model.satisfies (Formula.truth (.atom none)) t := fun h => h.2 h.1
    have hchoice (t : ℕ) : ¬ ((∃ s, t < s ∧ model.satisfies (.everywhere (.atom none)) s) ∧
        ¬ (¬ (¬ model.satisfies (.everywhere (.atom (some 0))) t ∧
              ¬ model.satisfies (.everywhere (.atom (some 1))) t ∧
              model.satisfies (Formula.truth (.atom none)) t) ∧
          ¬ (model.satisfies (.everywhere (.atom (some 0))) t ∧
              model.satisfies (.everywhere (.atom (some 1))) t) ∧
            model.satisfies (Formula.truth (.atom none)) t)) := by
      simp only [satisfies_range, satisfies_pair, htruth]
      rintro ⟨⟨s, hs, hs2⟩, h⟩
      obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
      all_goals simp at h
    exact ⟨hchoice 0, fun t _ => hchoice t⟩

-- The selected sequence is `0, 1`.
example (i : Fin 2 → Fin 2)
    (hi : ∀ j : Fin 2, model.satisfies (.everywhere (.atom (some (i j)))) j) : i = ![0, 1] :=
  existsUnique_sequence.unique hi fun j => by
    rw [satisfies_pair]
    fin_cases j <;> rfl

end Cslib.Modal.Spatiotemporal.PairMarkerTests
