/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CashSubtractionPovertyThresholds

open MathlibExt.GameTheory.CashSubtraction

namespace MathlibExtTest.GameTheory.CashSubtractionPovertyThresholds

private def R : Rules where
  sizes := {3, 5}
  nonempty := ⟨3, by simp⟩
  positive a ha := by simp at ha; omega

-- Both pairs are poor; in each the mover has precisely one dollar more. Only the second
-- advantage buys an additional minimum move. Thus raw cash comparison alone is insufficient.
example : ¬ R.Wins 24 5 4 ∧ R.Wins 24 6 5 := by
  exact ⟨(R.wins_of_poverty_comparisons ..).2 (by decide) (by decide),
    (R.wins_of_poverty_comparisons ..).1 (by decide) (by decide)⟩

-- From (24;6,5) both removals are legal. Payment comes from the active six dollars, and the
-- untouched five dollars become active next. Three is winning; spending five loses.
example : ¬ R.Wins (24 - 3) 5 (6 - 3) ∧ R.Wins (24 - 5) 5 (6 - 5) :=
  ⟨(R.wins_of_poverty_comparisons ..).2 (by decide) (by decide),
   (R.wins_of_poverty_comparisons ..).1 (by decide) (by decide)⟩

-- Empty heap, nonempty undersized heap, or insufficient cash: the same no-move rule applies.
private lemma stuck (n d e : ℕ) (h : n < 3 ∨ d < 3) : ¬ R.Wins n d e := by
  rintro hw
  obtain ⟨a, ha, hn, hd, _⟩ := (R.wins_iff ..).mp hw
  change a ∈ ({3, 5} : Finset ℕ) at ha
  simp at ha; omega

example : ¬ R.Wins 0 100 100 ∧ ¬ R.Wins 2 100 1 ∧ ¬ R.Wins 24 2 100 :=
  ⟨stuck 0 100 100 (Or.inl (by decide)), stuck 2 100 1 (Or.inl (by decide)),
    stuck 24 2 100 (Or.inr (by decide))⟩

-- Check the richer player's loss again using only legal moves, without either poverty theorem.
-- After any first removal of at least 3, at most 2 dollars remain. The other player can pay 3.
example : ¬ R.Wins 24 5 4 := by
  intro hw
  obtain ⟨a, ha, _, hd, hlose⟩ := (R.wins_iff ..).mp hw
  change a ∈ ({3, 5} : Finset ℕ) at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  apply hlose ((R.wins_iff ..).mpr ?_)
  exact ⟨3, by decide, by omega, by decide, stuck _ _ _ (Or.inr (by omega))⟩

-- Equality with a cutoff is nonpoor. At n=10 the two cutoffs are 6 and 5 respectively.
example : first R.m 10 = 6 ∧ second R.m 10 = 5 ∧ R.Wins 10 6 4 ∧ ¬ R.Wins 10 5 5 :=
  ⟨by decide, by decide, (R.poverty_classification ..).1 (by decide) (by decide),
    (R.poverty_classification ..).2.1 (by decide) (by decide)⟩

end MathlibExtTest.GameTheory.CashSubtractionPovertyThresholds
