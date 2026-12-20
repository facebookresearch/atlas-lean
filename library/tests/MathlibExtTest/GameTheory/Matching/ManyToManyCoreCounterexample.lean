/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.Matching.ManyToManyCoreCounterexample
import Mathlib.Tactic

/-!
# Tests for the core matching that is not individually rational

The rankings are those of the table, for `w₁` and `f₁`, `w₂` and `f₂`, and `w₃` and `f₃`. A market
with these rankings, the sets below `∅` ordered by size, satisfies the hypotheses of the theorem:
there its core matching `μ̂` is a core matching but not individually rational, firm `f₁` choosing
`{w₃}` from its partners `{w₂, w₃}`, and the diagonal matching `μ` is setwise stable but not a
core matching.
-/

namespace MathlibExtTest.GameTheory.Matching.ManyToManyCoreCounterexample

open Finset MathlibExt.Order MathlibExt.GameTheory.ManyToManyMatching
open MathlibExt.GameTheory.ManyToManyMatching.CoreCounterexample

/-- The rankings of `w₁` and `f₁`: `{3}, {2, 3}, {1, 3}, {1}, {2}` with the indices `0, 1, 2`. -/
example : ranking 0 = [{2}, {1, 2}, {0, 2}, {0}, {1}] := by decide

/-- The rankings of `w₂` and `f₂`: `{1}, {1, 3}, {1, 2}, {2}, {3}` with the indices `0, 1, 2`. -/
example : ranking 1 = [{0}, {0, 2}, {0, 1}, {1}, {2}] := by decide

/-- The rankings of `w₃` and `f₃`: `{2}, {1, 2}, {2, 3}, {3}, {1}` with the indices `0, 1, 2`. -/
example : ranking 2 = [{1}, {0, 1}, {1, 2}, {2}, {0}] := by decide

/-- `μ̂` matches `w₁` with `{f₂, f₃}`, `w₂` with `{f₁, f₃}` and `w₃` with `{f₁, f₂}`. -/
example : coreMatching.firms 0 = {1, 2} ∧ coreMatching.firms 1 = {0, 2} ∧
    coreMatching.firms 2 = {0, 1} := by decide

-- The score of a set: its position in the ranking followed by `∅`, and `4` plus its size for the
-- sets below `∅`.
private def score (i : Fin 3) (X : Finset (Fin 3)) : ℕ :=
  if X ∈ ranking i ++ [∅] then (ranking i ++ [∅]).idxOf X else 4 + X.card

private theorem score_injective : ∀ i : Fin 3, ∀ X Y : Finset (Fin 3),
    score i X = score i Y → X = Y := by
  decide

-- The preference that ranks the sets by score, smaller scores first.
private def byScore (i : Fin 3) : StrictTotalOrder (Finset (Fin 3)) where
  lt A B := score i A < score i B
  irrefl _ := lt_irrefl _
  trans h1 h2 := h1.trans h2
  total {A B} hAB := by
    rcases lt_trichotomy (score i A) (score i B) with h | h | h
    · exact Or.inl h
    · exact absurd (score_injective i A B h) hAB
    · exact Or.inr h

-- The market in which worker `i` and firm `i` rank the sets by score.
private def market : Market (Fin 3) (Fin 3) := ⟨byScore, byScore⟩

private theorem ranksAboveEmpty (i : Fin 3) : RanksAboveEmpty (byScore i) (ranking i) := by
  refine ⟨?_, fun T hT hT0 => ?_⟩
  · change (ranking i ++ [∅]).Pairwise (fun A B => score i A < score i B)
    revert i
    decide
  · change score i ∅ < score i T
    revert i T
    decide

/-- In this market, `μ̂` is a core matching. -/
example : coreMatching.IsCore market :=
  (core_not_individuallyRational market ranksAboveEmpty ranksAboveEmpty).1.1

/-- In this market, `μ̂` is not individually rational. -/
example : ¬ coreMatching.IsIndividuallyRational market :=
  (core_not_individuallyRational market ranksAboveEmpty ranksAboveEmpty).1.2.1

/-- In this market, `f₁` chooses `{w₃}` from its partners `{w₂, w₃}` at `μ̂`. -/
example : choice (market.prefF 0) {1, 2} = {2} := by
  apply choice_eq_of_forall_lt _ (by decide)
  change ∀ T ⊆ ({1, 2} : Finset (Fin 3)), T ≠ {2} → score 0 {2} < score 0 T
  decide

/-- In this market, `μ` is setwise stable but not a core matching. -/
example : diagonalMatching.IsSetwiseStable market ∧ ¬ diagonalMatching.IsCore market :=
  ⟨(core_not_individuallyRational market ranksAboveEmpty ranksAboveEmpty).2.1,
    (core_not_individuallyRational market ranksAboveEmpty ranksAboveEmpty).2.2.2.1⟩

end MathlibExtTest.GameTheory.Matching.ManyToManyCoreCounterexample
