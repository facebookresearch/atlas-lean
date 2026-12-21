/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.GameTheory.ConcurrentTerminalRewardSemantics
public import CSLibExtTest.GameTheory.ConcurrentTerminalRewardTests

/-!
# Tests for the probability semantics of concurrent terminal-reward games

In the two-state game of `CSLibExtTest.GameTheory.ConcurrentTerminalReward`, which moves from the
start `false` to the sink `true` paying `5`, the law of the runs from `false` is the point mass
at the run `hit` that moves to the sink at time one, so the expected payoff is `5`. From the
sink, the cylinder of a sequence that starts elsewhere has mass zero.
-/

namespace CSLibExtTest.GameTheory.ConcurrentTerminalRewardSemantics

open MeasureTheory Cslib.GameTheory.ConcurrentTerminalReward
open Cslib.ConcurrentTerminalRewardGamesWanted CSLibExtTest.GameTheory.ConcurrentTerminalReward

-- The only strategy profile, as a profile of `sinkGame`.
private noncomputable abbrev τ : ∀ i, Strategy sinkGame.arena i := σ

-- The prefix probabilities from `false` are those of the point mass at `hit`.
private theorem prefixProbability_toSink (r : ℕ → Bool) (n : ℕ) :
    prefixProbability toSink σ false r n = if ∀ t ≤ n, r t = hit t then 1 else 0 := by
  induction n with
  | zero => simp [prefixProbability, hit]
  | succ n ih =>
    have hstep : prefixProbability toSink σ false r (n + 1) =
        prefixProbability toSink σ false r n *
          nextProbability toSink σ (statePrefix r n) (r (n + 1)) := by
      simp only [prefixProbability, Finset.prod_range_succ]
      split_ifs <;> simp
    have hiff : (∀ t ≤ n + 1, r t = hit t) ↔ (∀ t ≤ n, r t = hit t) ∧ r (n + 1) = true := by
      constructor
      · exact fun h => ⟨fun t ht => h t (ht.trans n.le_succ), by simpa [hit] using h (n + 1) le_rfl⟩
      · rintro ⟨h, h'⟩ t ht
        rcases Nat.lt_or_eq_of_le ht with ht | rfl
        · exact h t (Nat.lt_succ_iff.1 ht)
        · simpa [hit] using h'
    rw [hstep, ih, nextProbability_eq]
    by_cases hA : ∀ t ≤ n, r t = hit t <;> by_cases hB : r (n + 1) = true <;> simp [hA, hB, hiff]

private theorem prefixProbability_eq (r : ℕ → Bool) (n : ℕ) :
    prefixProbability sinkGame.arena τ false r n = if ∀ t ≤ n, r t = hit t then 1 else 0 :=
  prefixProbability_toSink r n

-- The law of the runs from `false` is the point mass at `hit`.
private theorem law_eq :
    (concurrent_terminal_reward_game_wanted sinkGame).law τ false = Measure.dirac hit := by
  refine ((concurrent_terminal_reward_game_wanted sinkGame).unique τ false _ inferInstance
    fun r n => ?_).symm
  rw [Measure.dirac_apply, prefixProbability_eq]
  by_cases h : ∀ t ≤ n, r t = hit t
  · rw [ite_eq_left h, Set.indicator_of_mem fun t ht => (h t ht).symm]
    rfl
  · rw [ite_eq_right h, Set.indicator_of_notMem fun h' => h fun t ht => (h' t ht).symm]

/-- The expected payoff from the start is the sink's reward. -/
example : expectedPayoff (concurrent_terminal_reward_game_wanted sinkGame) false () τ = 5 := by
  have h : sinkGame.arena.Terminates hit := ⟨1, isFinal_true⟩
  unfold expectedPayoff
  rw [law_eq, integral_dirac]
  simp only [TerminalRewardGame.runReward, h, ↓reduceDIte]
  rfl

/-- From the sink, a cylinder of a sequence that starts at `false` has mass zero. -/
example : (concurrent_terminal_reward_game_wanted sinkGame).law τ true
    {r' | ∀ t ≤ 2, r' t = hit t} = 0 := by
  rw [(concurrent_terminal_reward_game_wanted sinkGame).cylinder]
  simp [prefixProbability, hit]

/-- The law gives full mass to the realizable runs. -/
example : ∀ᵐ r ∂(concurrent_terminal_reward_game_wanted sinkGame).law τ false,
    sinkGame.arena.IsRun r :=
  (concurrent_terminal_reward_game_wanted sinkGame).realizable τ false

end CSLibExtTest.GameTheory.ConcurrentTerminalRewardSemantics
