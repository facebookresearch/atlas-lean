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

`MathlibExt.ComputerScience.MachineLearning.GaleStewartLearning` defines the strategies,
induced play and payoffs and proves `learnerWins_isFinitelyDecidable`. Here `learningGame`
pairs the learner's winning set with that proof, using the general `GaleStewartGame` type
in which both move sets may vary from round to round.

In the online interpretation the second move is the opposite of the prediction.
`realizable_and_mistakes_of_adversaryWins` asks to show that when the adversary wins this play,
each finite prefix is realizable and the predictor makes a mistake on every example in it.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.GaleStewartLearning

/-- **Gale–Stewart games with round-dependent move sets.** Fix two sequences of sets $X_t$ and
$Y_t$. In round $t$, starting at $0$, the first player chooses a point of $X_t$ and the second
replies with an element of $Y_t$, both seeing all previous moves. With this protocol fixed,
a game is specified by the second player's winning set $W$ of infinite sequences of pairs.
Every play in $W$ must have a finite prefix of complete rounds whose every continuation is
in $W$. The first player wins on the complement.

Source: [O. Bousquet et al., *A Theory of Universal Learning*
(§3.2 and Appendix A.1) (not read; unverified)][bousquet2021universal]. -/
abbrev GaleStewartGame (X : ℕ → Type*) (Y : ℕ → Type*) :=
  {W : Set ((t : ℕ) → X t × Y t) // ∀ p ∈ W, ∃ n : ℕ, ∀ q, (∀ i < n, q i = p i) → q ∈ W}

/-- **Gale–Stewart games for learning.** For a class $H$ of binary functions on $X$, the first
player picks a point of $X$ and the second replies with a bit in each round. The second player
wins when some finite prefix has no function in $H$ matching every point and bit in it. This
includes the empty prefix if $H$ is empty. The first player wins otherwise. The game pairs
this winning set with its finite decidability: every winning play for the second player has
a prefix forcing a win regardless of the continuation.

Source: [O. Bousquet et al., *A Theory of Universal Learning*
(§3.2 and Appendix A.1) (not read; unverified)][bousquet2021universal]. -/
def learningGame {X : Type*} (H : Set (X → Bool)) :
    GaleStewartGame (fun _ => X) (fun _ => Bool) :=
  ⟨learnerWins H, learnerWins_isFinitelyDecidable H⟩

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
