/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.TwoRoundRunoff
import Mathlib.Data.Fintype.EquivFin

namespace MathlibExtTest.GameTheory.SocialChoice.TwoRoundRunoff

open MathlibExt.GameTheory.SocialChoice MathlibExt.GameTheory.SocialChoice.TwoRoundRunoff
open CondorcetCycle

-- With all first counts tied at one, a cutoff choice matters. A wins if C is left out;
-- C wins whichever rival joins it if C is admitted. All three pairwise contests are strict.
example : let p : Fin 6 → ℕ := ![0, 1, 0, 1, 1, 0]
    (∀ a, votes p a none = 1) ∧ Champion p 2 ∧ Wins p 0 ∧ ¬ Wins p 1 ∧ Wins p 2 := by
  unfold Champion Wins; decide

-- The five-ballot case ties only the two qualifiers, not the cutoff or final. These first
-- totals are those of Karlin–Peres Fig. 13.9 (p. 221) up to relabeling.
example : let p : Fin 6 → ℕ := ![0, 2, 0, 2, 1, 0]
    (∀ a, votes p a none = ![2, 2, 1] a) ∧ Champion p 2 ∧
    votes p 0 (some 1) = 3 ∧ votes p 1 (some 0) = 2 ∧ (∀ a, Wins p a ↔ a = 0) := by
  unfold Champion Wins; decide

-- A strict Condorcet winner can also miss a *tied* final. Either finalist is then permitted,
-- so this must not be counted as an example having a unique winner under all tie conventions.
example : let p : Fin 6 → ℕ := ![0, 3, 0, 3, 1, 1]
    Champion p 2 ∧ votes p 0 (some 1) = votes p 1 (some 0) ∧
      Wins p 0 ∧ Wins p 1 ∧ ¬ Wins p 2 := by unfold Champion Wins; decide

-- Strict majority shortcut, even when the two runners-up tie and neither gets first places.
example : let p : Fin 6 → ℕ := ![3, 0, 0, 0, 0, 0]
    (∀ a, Wins p a ↔ a = 0) := by unfold Wins; decide

-- Boundary of realizability: four firsts against two and two already stop the excluded
-- candidate from strictly beating the leader. This is an equality, not an outright majority.
example : ¬ ∃ p : Fin 6 → ℕ, votes p 0 none = 4 ∧ votes p 1 none = 2 ∧ votes p 2 none = 2 ∧
    Champion p 2 ∧ Wins p 0 ∧ votes p 1 (some 0) < votes p 0 (some 1) := by
  rw [totals_realizable_iff 4 2 2 (by decide) (by decide)]; decide

-- Empty electorate: no outright majority, every first count and head-to-head count is zero,
-- so every candidate is a possible winner, under both rules.
example : ∀ a, Wins (fun _ => 0) a := by unfold Wins; decide

example (a : Fin 3) : InstantRunoff.Wins (profile fun _ => 0) Finset.univ a :=
  (wins_iff_instantRunoff _ a).mp (by revert a; unfold Wins; decide)

-- Exactly half of the first places is not an outright majority. Here A has 3 of 6 first places
-- and then ties B in the final, so A and B are both possible winners and C is not.
example : let p : Fin 6 → ℕ := ![3, 0, 2, 0, 0, 1]
    (∀ a, votes p a none = ![3, 2, 1] a) ∧ votes p 0 (some 1) = votes p 1 (some 0) ∧
      (∀ a, Wins p a ↔ a ≠ 2) := by unfold Wins; decide

-- The bridge on the nine-voter profile: shared first-place counts, a strict pairwise majority
-- for C, and A as the only possible instant-runoff winner on the full slate.
example : InstantRunoff.firstVotes (profile ![0, 4, 0, 3, 2, 0]) Finset.univ 0 = 4 := by
  rw [firstVotes_profile]; decide

example : MajorityPrefers (profile ![0, 4, 0, 3, 2, 0]) 2 0 :=
  (champion_iff_majorityPrefers _ 2).mp nine_voters.2.2.1 0 (by decide)

example (a : Fin 3) : InstantRunoff.Wins (profile ![0, 4, 0, 3, 2, 0]) Finset.univ a ↔ a = 0 := by
  rw [← wins_iff_instantRunoff]; exact nine_voters.2.2.2 a

end MathlibExtTest.GameTheory.SocialChoice.TwoRoundRunoff
