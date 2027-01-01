/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.TheoryOfComputation.PartialObservationPlayLaw

/-!
# Pure strategies do as well as randomized ones in POMDPs: wanted statement

In a finite game of partial observation in which player 2 has a single action, a partially
observable Markov decision process, fix a state and an objective whose event on plays is
measurable. Every randomized observation-based strategy of player 1 can be replaced by a pure
observation-based strategy of player 1 that wins that objective from that state with at least the
same probability. This file states that result as a wanted statement, on the
games, strategies and play law of `CSLibExt.TheoryOfComputation.PartialObservationStochasticGames`
and `CSLibExt.TheoryOfComputation.PartialObservationPlayLaw`.

## Main statements

* `pure_observationBased_ge_of_singleAction₂`: the wanted statement.

## References

* [K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger,
  *Randomness for Free*][chatterjee2014randomnessArxiv]
-/

@[expose] public section

namespace Cslib.PurePOMDPStrategiesWanted

open MeasureTheory Cslib.PartialObservationStochasticGamesWanted

/-- **A pure observation-based strategy does as well as a randomized one in a POMDP (wanted).**
Let `G` be a finite game of partial observation in which player 2 has exactly one action, let `s`
be a state, and let `φ` be an objective whose event on plays is measurable. Whenever `σ` is a
randomized strategy of player 1 that is observation-based, some pure strategy `σ'` of player 1
that is observation-based satisfies, for every strategy `π` of player 2: the probability of `φ`
from `s` under the play law with `σ` and `π` is at most its probability under the play law with
`σ'` and `π`.

Source: [K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, *Randomness for Free*
(Lemma 1, p. 18)][chatterjee2014randomnessArxiv]. -/
theorem_wanted pure_observationBased_ge_of_singleAction₂ (G : Game)
    (hG : ∃ b : G.Action₂, ∀ b', b' = b) (s : G.State) (φ : Objective G)
    (hφ : MeasurableSet (objectiveEvent φ)) (σ : Strategy G G.Action₁)
    (hσ : observationBased₁ σ) :
    ∃ σ' : Strategy G G.Action₁, pureStrategy σ' ∧ observationBased₁ σ' ∧
      ∀ π : Strategy G G.Action₂,
        ((playLaw G).law s σ π : Measure (Play G)) (objectiveEvent φ) ≤
          ((playLaw G).law s σ' π : Measure (Play G)) (objectiveEvent φ)

end Cslib.PurePOMDPStrategiesWanted
