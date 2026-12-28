/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.OnlineClassification
public import MathlibExt.ComputerScience.MachineLearning.GaleStewartLearning

/-!
# Gale–Stewart games for learning and mistakes in online classification

`MathlibExt.ComputerScience.MachineLearning.GaleStewartLearning` defines `GaleStewartGame`
with round-dependent move sets and its binary learning instance `learningGame`. The latter
pairs the learner's winning set with the proof `learnerWins_isFinitelyDecidable`.

In the online interpretation the second move is the opposite of the prediction.
`realizable_and_mistakes_of_adversaryWins` asks to show that when the adversary wins this play,
each finite prefix is realizable and the predictor makes a mistake on every example in it.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.GaleStewartLearning

/-- **Forcing a mistake in every round.** Let $H$ be a class of binary functions on $X$.
After each history of labelled examples the adversary $A$ chooses a point, and a deterministic
online learner predicts a bit from the history and that point. Use the opposite bit as the
second player's reply. If the adversary wins the resulting play, then for every $n ≥ 0$ the
first $n$ examples are consistent with some member of $H$ and the learner makes $n$ mistakes
on them. The consistent function may depend on $n$.

Source: [O. Bousquet et al., *A Theory of Universal Learning*
(§3.2 and Appendix A.1) (not read; unverified)][bousquet2021universal]. -/
theorem_wanted realizable_and_mistakes_of_adversaryWins {X : Type*} (H : Set (X → Bool))
    (A : AdversaryStrategy X) (predict : LearnerStrategy X) :
    let p := play A (fun h x => !(predict h x))
    p ∈ adversaryWins H → ∀ n : ℕ,
      PACLearning.Realizable H (fun i : Fin n => p i) ∧
        OnlineClassification.mistakes predict (MathlibExt.SetTheory.Determinacy.history p n) = n

end Cslib.MachineLearning.GaleStewartLearning
