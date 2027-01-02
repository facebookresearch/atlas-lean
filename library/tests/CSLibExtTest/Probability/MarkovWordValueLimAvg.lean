/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Probability.MarkovWordValueLimAvg

/-!
# Tests for infinite expectations of infinite-word values

* An automaton with no start state gives no word a run, so under any Markov source the
  expectation of the infinite-word value is `⊤`.
* An automaton whose only state is a start state, with a loop of weight `-1` for every letter, gives
  every word a run, so the expectation is not `⊤`; it is `-1`.
-/

namespace CSLibExtTest.Probability.MarkovWordValueLimAvg

open MeasureTheory Cslib.Automata.WordProbability

/-- No start state: no word has a run. -/
private def noStart : WeightedNFA Bool Unit where
  start := ∅
  accept := Set.univ
  step _ _ := Set.univ
  weight _ _ _ _ := 0

/-- One state, which is a start state, with a loop of weight `-1` for every letter. -/
private def negOne : WeightedNFA Bool Unit where
  start := Set.univ
  accept := Set.univ
  step _ _ := Set.univ
  weight _ _ _ _ := -1

example : MeasurableSet {w : ℕ → Bool | Nonempty (negOne.InfiniteRun w)} :=
  negOne.measurableSet_nonempty_infiniteRun

example : signedMean (MarkovSource.uniform Bool).wordLaw.completion noStart.limAvgValue = ⊤ := by
  rw [limAvg_expectation_eq_top_iff]
  have h : {w : ℕ → Bool | ¬ Nonempty (noStart.InfiniteRun w)} = Set.univ :=
    Set.eq_univ_of_forall fun w ⟨r⟩ => r.starts
  rw [h, measure_univ]
  exact one_pos

example : signedMean (MarkovSource.uniform Bool).wordLaw.completion negOne.limAvgValue ≠ ⊤ := by
  rw [Ne, limAvg_expectation_eq_top_iff, not_lt, nonpos_iff_eq_zero]
  have h : {w : ℕ → Bool | ¬ Nonempty (negOne.InfiniteRun w)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun w hw =>
      hw ⟨⟨fun _ => (), Set.mem_univ _, fun _ => Set.mem_univ _⟩⟩
  rw [h, measure_empty]

end CSLibExtTest.Probability.MarkovWordValueLimAvg
