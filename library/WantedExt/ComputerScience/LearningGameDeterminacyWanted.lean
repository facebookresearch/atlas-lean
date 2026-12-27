/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.InfiniteLittlestoneTrees
public import MathlibExt.ComputerScience.MachineLearning.GaleStewartLearning
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Determinacy of the learning game (wanted statement)

For a concept class `H ⊆ {0,1}^X`, let `𝔊` be the learning Gale–Stewart game of `H`: in each
round the adversary `P_A` plays a point of `X` and the learner `P_L` replies with a bit; `P_L`
wins once the version space is empty and `P_A` wins if it never is. The game and its winning
sets are `Cslib.MachineLearning.GaleStewartLearning.learningGame`, `learnerWins` and
`adversaryWins`. The statement below says that `𝔊` is determined, that `P_A` has a winning
strategy exactly when `H` has an infinite Littlestone tree
(`Cslib.MachineLearning.Littlestone.hasInfiniteLittlestoneTree`), and that under a Polish
measurability hypothesis the winning player has a universally measurable winning strategy.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.ComputerScience.LearningGameDeterminacyWanted

open Cslib.MachineLearning.GaleStewartLearning
open Cslib.MachineLearning.Littlestone

/-- **Determinacy of the learning game.** Let $H \subseteq \{0,1\}^X$ be a class of binary
functions on a set $X$, and let $\mathfrak{G}$ be the learning Gale–Stewart game of $H$: in
each round the adversary $P_A$ plays a point of $X$ and the learner $P_L$ replies with a bit,
$P_L$ wins a play as soon as the version space over the examples seen so far is empty, and
$P_A$ wins if it never is. Then exactly one of the two players has a winning strategy in
$\mathfrak{G}$; the adversary $P_A$ has a winning strategy if and only if $H$ has an
infinite Littlestone tree, so the learner $P_L$ has one if and only if $H$ has none. If
moreover $X$ is a Polish space and $H$ is measurable, witnessed by a Polish space $\Theta$ and
a Borel map $h : \Theta \times X \to \{0,1\}$ with
$H = \{h(\theta, \cdot) : \theta \in \Theta\}$, then the winning player has a universally
measurable winning strategy: for every round, the map the strategy induces on finite histories
of that length agrees almost everywhere with a Borel map for every finite Borel measure. In
particular, when $H$ has no infinite Littlestone tree, $P_L$ has such a strategy.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of
Universal Learning*, STOC (2021), arXiv:2011.04483, Theorem A.1, Lemma 3.2, Definition 3.3 and
Corollary 3.5 (with Theorem B.1). -/
theorem_wanted learningGame_determined_adversaryWins_iff_infiniteLittlestoneTree
    {X : Type*} (H : Set (X → Bool)) :
    let AdvWins : Prop :=
      ∃ A : AdversaryStrategy X, ∀ L : LearnerStrategy X, play A L ∈ adversaryWins H
    let LeaWins : Prop :=
      ∃ L : LearnerStrategy X, ∀ A : AdversaryStrategy X, play A L ∈ learnerWins H
    (AdvWins ∧ ¬LeaWins ∨ ¬AdvWins ∧ LeaWins)
    ∧ (AdvWins ↔ hasInfiniteLittlestoneTree H)
    ∧ (LeaWins ↔ ¬ hasInfiniteLittlestoneTree H)
    ∧ ∀ [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X],
      (∃ (Θ : Type*) (tΘ : TopologicalSpace Θ) (_ : @PolishSpace Θ tΘ)
        (mΘ : MeasurableSpace Θ) (_ : @BorelSpace Θ tΘ mΘ) (h : Θ × X → Bool),
        letI := tΘ; letI := mΘ
        Measurable h ∧ H = Set.range fun θ => fun x => h (θ, x)) →
      (AdvWins → ∃ A : AdversaryStrategy X,
        (∀ L : LearnerStrategy X, play A L ∈ adversaryWins H)
        ∧ ∀ (n : ℕ) (μ : MeasureTheory.Measure (Fin n → X × Bool)),
          MeasureTheory.IsFiniteMeasure μ →
          AEMeasurable (fun s : Fin n → X × Bool => A (List.ofFn s)) μ)
      ∧ (LeaWins → ∃ L : LearnerStrategy X,
        (∀ A : AdversaryStrategy X, play A L ∈ learnerWins H)
        ∧ ∀ (n : ℕ) (μ : MeasureTheory.Measure ((Fin n → X × Bool) × X)),
          MeasureTheory.IsFiniteMeasure μ →
          AEMeasurable (fun p : (Fin n → X × Bool) × X => L (List.ofFn p.1) p.2) μ)
      ∧ (¬ hasInfiniteLittlestoneTree H → ∃ L : LearnerStrategy X,
        (∀ A : AdversaryStrategy X, play A L ∈ learnerWins H)
        ∧ ∀ (n : ℕ) (μ : MeasureTheory.Measure ((Fin n → X × Bool) × X)),
          MeasureTheory.IsFiniteMeasure μ →
          AEMeasurable (fun p : (Fin n → X × Bool) × X => L (List.ofFn p.1) p.2) μ)

end WantedExt.ComputerScience.LearningGameDeterminacyWanted
