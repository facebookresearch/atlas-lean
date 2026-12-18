/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.MachineLearning.PACLearning.VersionSpace
public import MathlibExt.SetTheory.Determinacy.GaleStewart

/-!
# The learning game is a Gale–Stewart game (wanted statement)

A Gale–Stewart game is an infinite two-player game of perfect information in which the players
`P_A` and `P_L` alternate moves and `P_L` wins exactly on the plays in a set `W` that is
finitely decidable: every play in `W` has a finite prefix forcing every continuation into `W`
(`IsFinitelyDecidable`); `P_A` wins every play outside `W`.

For a concept class `H ⊆ {0,1}^X`, the version space after finitely many labeled examples is
`Cslib.MachineLearning.PACLearning.VersionSpace`. In the learning game `𝔊`, each round `P_A`
plays `ξ ∈ X` and then `P_L` plays `η ∈ {0,1}`; `P_L` wins in the first round with an empty
version space (`learnerWins`), and `P_A` wins if this never happens (`adversaryWins`). The
winning set of `P_L` is finitely decidable, so `𝔊` is a Gale–Stewart game
(`learnerWins_isFinitelyDecidable`).

Rounds are counted from `0`: a play is `p : ℕ → X × Bool`. In the online-learning reading,
`η` is the label opposite to the learner's prediction, so an adversary keeping the version
space nonempty forces a mistake in every round (cf.
`Cslib.MachineLearning.OnlineClassification.regret`).

The wanted statement concerns the payoff sets and their finite decidability only; it does not
formalize the opposite-prediction reading as a separate claim.

The turn order within a round is causal: `P_A` chooses `ξ_τ` from the completed rounds
`(ξ₁, η₁), …, (ξ_{τ-1}, η_{τ-1})` only, and `P_L` then chooses `η_τ` from those rounds and the
current `ξ_τ`, never from later moves. `AdversaryStrategy` and `LearnerStrategy` are such
strategies, each a single function of the list of completed rounds (whose length is the round
index), which is the sequence of functions `f_t`, `g_t` of Appendix A.1 with the round read off
the length of the list. `play` is the play they induce. Its first `n` rounds are the sample
`fun i : Fin n => play A L i` that `learnerWins` reads, so the payoff sets above apply to it
unchanged: `P_L` wins when `play A L ∈ learnerWins H` and `P_A` wins when
`play A L ∈ adversaryWins H`. `play_eq` states the recursion that defines `play`, with the
completed rounds written as `MathlibExt.SetTheory.Determinacy.history (play A L) n`, the list of
the first `n` terms of a sequence; the same-alphabet game of `MathlibExt.SetTheory.Determinacy`,
whose players alternate by the parity of the turn, can encode typed turns, and the typed turns of
the learning game are stated here directly.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of
Universal Learning*, STOC (2021), arXiv:2011.04483, Section 3.2 and Appendix A.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.GaleStewartLearning

open Set

/-- **Finite decidability of a winning set.** A set `W` of infinite plays is finitely decidable
when every play in `W` has a finite prefix forcing every continuation into `W`: from some round
`n` on, only the first `n` moves matter. This is the Gale–Stewart condition on the winning set
of `P_L` (Bousquet et al., *A Theory of Universal Learning*, STOC (2021), arXiv:2011.04483,
Section 3.2). -/
def IsFinitelyDecidable {A : Type*} (W : Set (ℕ → A)) : Prop :=
  ∀ p ∈ W, ∃ n, ∀ q, (∀ i < n, q i = p i) → q ∈ W

/-- **Winning plays for the learner** in the learning game `𝔊`: the plays on which the version
space `Cslib.MachineLearning.PACLearning.VersionSpace` of `H` is empty after some finite number
of rounds. `P_L` wins in round `τ` when `H_{ξ₁,η₁,…,ξ_τ,η_τ} = ∅`; the finite sample is the
round pairs `p i` for `i : Fin n`. -/
def learnerWins {X : Type*} (H : Set (X → Bool)) : Set (ℕ → X × Bool) :=
  {p | ∃ n, Cslib.MachineLearning.PACLearning.VersionSpace H (fun i : Fin n => p i) = ∅}

/-- **Winning plays for the adversary** in the learning game `𝔊`: every play outside
`learnerWins`. `P_A` wins exactly when the version space stays nonempty after every finite
number of rounds. -/
def adversaryWins {X : Type*} (H : Set (X → Bool)) : Set (ℕ → X × Bool) :=
  (learnerWins H)ᶜ

/-- **Strategy of the adversary `P_A`** in the learning game `𝔊`. In round `τ`, `P_A` chooses its
point `ξ_τ ∈ X` from the completed rounds only: the list `[(ξ₁, η₁), …, (ξ_{τ-1}, η_{τ-1})]` of
the moves of both players so far, oldest first, whose length `τ - 1` is the round index counted
from `0`. It cannot depend on the move `η_τ` of `P_L`, which is made afterwards, nor on any later
move. A strategy of Appendix A.1 is a sequence of functions of the position of each round; here
one function of the list of completed rounds covers every round at once.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of
Universal Learning*, STOC (2021), arXiv:2011.04483, Section 3.2 and Appendix A.1. -/
abbrev AdversaryStrategy (X : Type*) : Type _ := List (X × Bool) → X

/-- **Strategy of the learner `P_L`** in the learning game `𝔊`. In round `τ`, after `P_A` has
chosen `ξ_τ ∈ X`, `P_L` chooses its label `η_τ ∈ {0,1}` (`Bool`) from the completed rounds
`[(ξ₁, η₁), …, (ξ_{τ-1}, η_{τ-1})]`, oldest first, and the current point `ξ_τ`. It cannot depend
on any later move. A strategy of Appendix A.1 is a sequence of functions of the position of each
round; here one function of the list of completed rounds and the current point covers every
round at once.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of
Universal Learning*, STOC (2021), arXiv:2011.04483, Section 3.2 and Appendix A.1. -/
abbrev LearnerStrategy (X : Type*) : Type _ := List (X × Bool) → X → Bool

/-- **The play induced by a pair of strategies** in the learning game `𝔊`. For a strategy `A` of
`P_A` and a strategy `L` of `P_L`, `play A L n` is the round `(ξ, η)` played in round `n`, counted
from `0`: with `h` the list of the completed rounds `play A L 0, …, play A L (n - 1)`, oldest
first, `P_A` plays `ξ = A h` and then `P_L` plays `η = L h ξ`. The play `play A L : ℕ → X × Bool`
is a play of the game in the sense of `learnerWins` and `adversaryWins`, whose first `n` rounds
`fun i : Fin n => play A L i` are the sample the version space is taken over.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of
Universal Learning*, STOC (2021), arXiv:2011.04483, Section 3.2 and Appendix A.1. -/
def play {X : Type*} (A : AdversaryStrategy X) (L : LearnerStrategy X) (n : ℕ) : X × Bool :=
  let h := List.ofFn fun i : Fin n => play A L i
  (A h, L h (A h))
termination_by n
decreasing_by exact i.isLt

/-- **Each round of the induced play is causal.** Let $X$ be a set of points. In the learning game
$\mathfrak{G}$, a round is a pair $(\xi, \eta)$: the adversary $P_A$ chooses a point
$\xi \in X$, and then the learner $P_L$ chooses a label $\eta \in \{0, 1\}$ (`Bool`). Let $A$ be a
strategy of $P_A$, a map from each finite list of rounds to a point of $X$, and $L$ a strategy of
$P_L$, a map from each finite list of rounds and each point of $X$ to a label. The play
$(\xi_0, \eta_0), (\xi_1, \eta_1), \dots$ that $A$ and $L$ induce, with rounds counted from $0$,
satisfies $\xi_n = A(h_n)$ and $\eta_n = L(h_n, \xi_n)$ for every round $n$, where
$h_n = ((\xi_0, \eta_0), \dots, (\xi_{n-1}, \eta_{n-1}))$ is the list of the rounds completed
before round $n$, oldest first, and $h_0$ is the empty list. These equations are the recursion
that defines the induced play: $P_A$ chooses $\xi_n$ from the completed rounds only, and $P_L$
chooses $\eta_n$ from them and $\xi_n$, never from a later move. In Lean, $h_n$ is the history
`MathlibExt.SetTheory.Determinacy.history` of the play at time $n$.

Source: O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of
Universal Learning*, STOC (2021), arXiv:2011.04483, Section 3.2 and Appendix A.1. -/
theorem play_eq {X : Type*} (A : AdversaryStrategy X) (L : LearnerStrategy X) (n : ℕ) :
    play A L n =
      (A (MathlibExt.SetTheory.Determinacy.history (play A L) n),
        L (MathlibExt.SetTheory.Determinacy.history (play A L) n)
          (A (MathlibExt.SetTheory.Determinacy.history (play A L) n))) := by
  rw [play]
  rfl

/-- **The learning game is a Gale–Stewart game.** For every concept class `H ⊆ {0,1}^X`, the
winning set `learnerWins H` of `P_L` in the learning game `𝔊` is finitely decidable: once the
version space is empty after some rounds, it stays empty whatever follows. This states finite
decidability of the payoff set, not determinacy of the game. Source: O. Bousquet, S. Hanneke,
S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal Learning*, STOC (2021),
arXiv:2011.04483, Section 3.2 and Appendix A.1. -/
theorem_wanted learnerWins_isFinitelyDecidable {X : Type*} (H : Set (X → Bool)) :
    IsFinitelyDecidable (learnerWins H)

end Cslib.MachineLearning.GaleStewartLearning
