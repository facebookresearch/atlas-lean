/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Probability.WordValues

/-!
# Expectations of infinite-word values under Markov sources

A weighted automaton assigns each infinite word the least upper mean weight of its runs, or `⊤`
when the word has no run. Under the law of the words that a finite Markov source emits, this file
shows that the negative part of that value has a finite expectation.

## Main results

* `limAvg_negativePart_lt_top`: the negative part of the infinite-word value has a finite
  integral for the completed word law of a Markov source.

## Implementation notes

The automaton has finitely many transitions, so its weights have a lower bound `lo`, and every
infinite word's value is at least `lo`: a run's upper mean weight is at least `lo`, and a word
with no run has value `⊤`. The negative part of the value is then at most `max (-lo) 0`, and the
word law is a probability measure.

The theorem keeps the namespace `Cslib.Automata.WordProbability` in which it was stated, so its
full name matches its page.

## References

* [J. Michaliszyn and J. Otop, *Non-deterministic weighted automata evaluated over Markov
  chains* (Section 2.1)][michaliszyn2020nondeterministic]: the probabilistic semantics of
  weighted automata.
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open MeasureTheory
open scoped ENNReal

variable {α Q S : Type*} [Fintype α] [Fintype Q] [Fintype S]

section InfiniteWords
variable [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Under a Markov source the negative part of the infinite-word value has finite expectation for
the completed word law $\bar\mu$: $\int \max(-\mathrm{limAvgValue}(w), 0)\,d\bar\mu(w) < \infty$. -/
theorem limAvg_negativePart_lt_top (A : WeightedNFA α Q) (M : MarkovSource α S) :
    (∫⁻ w, (-(A.limAvgValue w)).toENNReal ∂M.wordLaw.completion) < ⊤ := by
  obtain ⟨lo, hi, hb⟩ := A.exists_weight_bounds
  have hμ : M.wordLaw.completion Set.univ = 1 := by
    change M.wordLaw Set.univ = 1
    simp
  calc (∫⁻ w, (-(A.limAvgValue w)).toENNReal ∂M.wordLaw.completion)
      ≤ ∫⁻ _, ((-(lo : ℝ) : ℝ) : EReal).toENNReal ∂M.wordLaw.completion :=
        lintegral_mono fun w => EReal.toENNReal_le_toENNReal <| by
          rw [EReal.coe_neg, EReal.neg_le_neg_iff]
          exact A.le_limAvgValue lo hi hb w
    _ = ENNReal.ofReal (-(lo : ℝ)) := by
        rw [lintegral_const, hμ, mul_one, EReal.real_coe_toENNReal]
    _ < ⊤ := ENNReal.ofReal_lt_top

end InfiniteWords

end Cslib.Automata.WordProbability
