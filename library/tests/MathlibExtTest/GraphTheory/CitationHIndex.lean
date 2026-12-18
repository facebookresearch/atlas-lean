/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CitationHIndex
import Mathlib.Tactic.FinCases

/-!
# Fixed-corpus citation sensitivity tests

Targets 0 through 3 and sources 4 through 7 are work keys, not row identifiers. The two
reference tables have the same number of links. The unobserved fourth target is retained.
-/

namespace CitationHIndexTest

open Finset MathlibExt.GraphTheory.Bibliometrics
open MathlibExt.GraphTheory.ReferenceRowsCitationCountsWanted

private abbrev W := Fin 8
private def targets : Finset W := {0, 1, 2, 3}
private def sources : Finset W := {4, 5, 6, 7}
private def first : Finset (W × W) :=
  {(4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2), (6, 0), (6, 1)}
private def second : Finset (W × W) := insert (7, 0) (first.erase (6, 1))

private theorem eval_index (P : Finset W) (E : Finset (W × W)) :
    corpusHIndex P E = Nat.findGreatest
      (fun h : ℕ ↦ h ≤ (P.filter (fun v ↦ h ≤ (E.filter (fun e ↦ e.2 = v)).card)).card) P.card :=
  hIndex_natCast ..

example : first.card = 8 ∧ second.card = 8 ∧
    corpusHIndex targets first = 2 ∧ corpusHIndex targets second = 2 ∧
    corpusHIndex targets (insert (6, 2) first) = 3 ∧
    corpusHIndex targets (insert (7, 0) first) = 2 ∧
    corpusHIndex targets (insert (4, 0) first) = 2 := by
  simp only [eval_index]; decide

-- Count two different records for the same link once; exclude the self-link even when
-- source and target sets overlap. The target with no admissible incoming row counts zero.
private def resolve (i : Fin 3) : W × W := if i = 2 then (1, 1) else (4, 0)
private theorem observed :
    citationPairs targets (insert 1 sources) Set.univ resolve = {(4, 0)} := by
  classical
  ext e; simp only [citationPairs, mem_filter, mem_singleton, Set.mem_univ, true_and]
  constructor
  · rintro ⟨_, ne, r, rfl⟩; fin_cases r <;> simp_all [resolve]
  · rintro rfl; exact ⟨by decide, by decide, 0, rfl⟩

example : (observedCitationCount targets (insert 1 sources) Set.univ resolve).val
      ⟨0, by decide⟩ = 1 ∧
    (observedCitationCount targets (insert 1 sources) Set.univ resolve).val ⟨1, by decide⟩ = 0 ∧
    corpusHIndex targets (citationPairs targets (insert 1 sources) Set.univ resolve) = 1 := by
  simp only [(observedCitationCount _ _ _ _).property, observed, eval_index]; decide

-- Only six distinct extra pairs, not five, can raise counts (2, 1, 0) to a three-work core.
private def three : Finset W := {0, 1, 2}
private def base : Finset (W × W) := {(4, 0), (5, 0), (4, 1)}
private def possible : Finset (W × W) := ({4, 5, 6} : Finset W).product three

example (b : ℕ) :
    (∃ A ⊆ possible \ base, A.card ≤ b ∧ 3 ≤ corpusHIndex three (base ∪ A)) ↔ 6 ≤ b := by
  rw [corpusHIndex_completion_iff _ _ _ (by decide)]
  constructor
  · rintro ⟨T, sub, card, _, cost⟩
    obtain rfl : T = three := eq_of_subset_of_card_le sub (by rw [card]; decide)
    exact (show (∑ v ∈ three, (3 - (base.filter fun e ↦ e.2 = v).card)) = 6 by decide) ▸ cost
  · intro ok; refine ⟨three, Subset.rfl, by decide, by decide, ?_⟩
    rwa [show (∑ v ∈ three, (3 - (base.filter fun e ↦ e.2 = v).card)) = 6 by decide]

-- Even an unlimited budget cannot compensate for missing eligible sources at one target.
example (b : ℕ) : ¬ ∃ A ⊆ possible.erase (6, 2) \ base,
    A.card ≤ b ∧ 3 ≤ corpusHIndex three (base ∪ A) := by
  rw [corpusHIndex_completion_iff _ _ _ (by decide)]
  rintro ⟨T, sub, card, room, _⟩
  obtain rfl : T = three := eq_of_subset_of_card_le sub (by rw [card]; decide)
  have := room 2 (by decide); exact (by decide : ¬ 3 ≤
    ((possible.erase (6, 2)).filter (fun e ↦ e.2 = 2)).card) this

-- Counts (3, 3, 3, 0): retracting one pair breaks level three, but dropping below level two
-- requires four retractions. One deletion at each of two targets leaves both at level two.
private def high := insert ((6, 2) : W × W) first

example : (∃ R ⊆ high, R.card ≤ 1 ∧ corpusHIndex targets (high \ R) < 3) ∧
    (∃ R ⊆ high, R.card ≤ 4 ∧ corpusHIndex targets (high \ R) < 2) ∧
    ¬ ∃ R ⊆ high, R.card ≤ 3 ∧ corpusHIndex targets (high \ R) < 2 := by
  simp only [corpusHIndex_retraction_iff targets high 3 1 (by decide),
    corpusHIndex_retraction_iff targets high 2 4 (by decide),
    corpusHIndex_retraction_iff targets high 2 3 (by decide)]
  decide

-- Two different observations resolving to (4,0) represent the very same pair. A self-link
-- from an eligible work to a target remains excluded, independently of whether rows repeat.
example : citationPairs targets (insert 1 sources) (insert 1 ({0} : Set (Fin 3))) resolve =
      citationPairs targets (insert 1 sources) {0} resolve ∧
    citationPairs targets (insert 1 sources) (insert 2 ({0} : Set (Fin 3))) resolve =
      citationPairs targets (insert 1 sources) {0} resolve := by
  have pair : resolve 1 ∈ citationPairs targets (insert 1 sources) {0} resolve := by
    classical
    simp only [citationPairs, Finset.mem_filter]
    exact ⟨by decide, by decide, 0, rfl, rfl⟩
  refine ⟨(corpusHIndex_add_row targets _ {0} resolve 1).2.mpr (.inl pair), ?_⟩
  exact (corpusHIndex_add_row targets _ {0} resolve 2).2.mpr (.inr (.inr (.inr rfl)))

-- Threshold zero is attainable without a single pair, even for an empty corpus.
example : ∃ A ⊆ (∅ : Finset (W × W)) \ ∅, A.card ≤ 0 ∧
    0 ≤ corpusHIndex (∅ : Finset W) (∅ ∪ A) := by
  apply (corpusHIndex_completion_iff _ _ _ (Finset.Subset.rfl) 0 0).mpr
  exact ⟨∅, Finset.Subset.rfl, rfl, by simp, by simp⟩

end CitationHIndexTest
