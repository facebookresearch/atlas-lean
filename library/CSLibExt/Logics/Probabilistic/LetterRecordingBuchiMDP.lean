/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.MarkovDecisionProcess
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The letter-recording MDP of a probabilistic Büchi automaton

A rational probabilistic Büchi automaton reads one letter at each step and moves to a random state,
with rational probabilities that depend on its current state and on the letter. Its letter-recording
Markov decision process lets a scheduler choose the letters: a state pairs a state of the automaton
with the letter last read, or with a marker before the first letter; the actions are the letters;
and the labels record the letter last read and whether the state of the automaton is accepting.

## Main definitions

* `Cslib.Probabilistic.LetterRecordingBuchiMDP.RationalPBA`: rational probabilistic Büchi automata.
* `Cslib.Probabilistic.LetterRecordingBuchiMDP.RationalPBA.letterRecordingInitial`: the initial
  distribution of the letter-recording MDP.
* `Cslib.Probabilistic.LetterRecordingBuchiMDP.RationalPBA.letterRecordingMDP`: the letter-recording
  MDP, with a chosen state of the form `(q₀, none)` as its single initial state.

## Implementation notes

The states of the letter-recording MDP are `Q × Option Λ`, where `none` is the marker read before
the first letter. Its atomic propositions are `Option Λ`, where `some α` is the letter proposition
of `α` and `none` is the accepting proposition. The structure
`Cslib.Probabilistic.MarkovDecisionProcessWanted.MDP` has a single initial state, while the
letter-recording MDP of the source has an initial distribution, which is
`RationalPBA.letterRecordingInitial` here.

## References

* R. Dimitrova, B. Finkbeiner and H. Torfah, *Probabilistic Hyperproperties of Markov Decision
  Processes*, arXiv:2005.03362v3: Section 2.1, Definition 1, p. 4, and Section 3.6,
  proof of Theorem 1, pp. 13–14.
-/

public section

open scoped ENNReal

namespace Cslib.Probabilistic.LetterRecordingBuchiMDP

open Cslib.Probabilistic.MarkovDecisionProcessWanted

/-- **Rational probabilistic Büchi automaton.** A rational probabilistic Büchi automaton
$B = (Q, \Lambda, \delta, \mu, F)$ with finite state set $Q$ and alphabet $\Lambda$ has, for
every state $q$ and letter $\alpha$, a probability distribution $\delta(q, \alpha, \cdot)$ on $Q$
with rational values, an initial probability distribution $\mu$ on $Q$ with rational values, and a
set $F \subseteq Q$ of accepting states.

Source: R. Dimitrova, B. Finkbeiner and H. Torfah, *Probabilistic Hyperproperties of Markov
Decision Processes*, arXiv:2005.03362v3, Section 3.6, proof of Theorem 1, p. 13, where
the probabilities are real numbers in $[0, 1]$; rational probabilities are as on the ATLAS roadmap
page *Letter-recording MDP of a probabilistic Büchi automaton*. -/
structure RationalPBA (Q Λ : Type*) [Fintype Q] where
  /-- The transition probabilities: `trans q α q'` is the probability $\delta(q, \alpha, q')$ of
  moving from `q` to `q'` on reading `α`. -/
  trans : Q → Λ → Q → ℚ
  /-- The initial probabilities: `init q` is $\mu(q)$. -/
  init : Q → ℚ
  /-- The set $F$ of accepting states. -/
  accepting : Set Q
  /-- Every transition probability is nonnegative. -/
  trans_nonneg : ∀ q α q', 0 ≤ trans q α q'
  /-- For every state and letter, the transition probabilities sum to one. -/
  trans_sum : ∀ q α, ∑ q', trans q α q' = 1
  /-- Every initial probability is nonnegative. -/
  init_nonneg : ∀ q, 0 ≤ init q
  /-- The initial probabilities sum to one. -/
  init_sum : ∑ q, init q = 1

namespace RationalPBA

variable {Q Λ : Type*} [Fintype Q]

-- The probability mass function of a family of nonnegative rationals summing to one.
private noncomputable def pmfOfRat (f : Q → ℚ) (hf : ∀ q, 0 ≤ f q) (hs : ∑ q, f q = 1) : PMF Q :=
  PMF.ofFintype (fun q => ENNReal.ofReal (f q)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => by exact_mod_cast hf q)]
    have : ∑ q, ((f q : ℚ) : ℝ) = ((∑ q, f q : ℚ) : ℝ) := by push_cast; rfl
    rw [this, hs]
    simp)

private theorem pmfOfRat_apply (f : Q → ℚ) (hf : ∀ q, 0 ≤ f q) (hs : ∑ q, f q = 1) (q : Q) :
    pmfOfRat f hf hs q = ENNReal.ofReal (f q) :=
  rfl

/-- **Initial distribution of the letter-recording MDP.** For a rational probabilistic Büchi
automaton $B$ with initial distribution $\mu$, the probability distribution on the states
$Q \times (\Lambda \cup \{\bot\})$ of its letter-recording MDP, here `Q × Option Λ` with `none` for
$\bot$, that gives mass $\mu(q)$ to $(q, \bot)$ and zero mass to every other state.

Source: R. Dimitrova, B. Finkbeiner and H. Torfah, *Probabilistic Hyperproperties of Markov
Decision Processes*, arXiv:2005.03362v3, Section 3.6, proof of Theorem 1, p. 14. -/
noncomputable def letterRecordingInitial (B : RationalPBA Q Λ) : PMF (Q × Option Λ) :=
  (pmfOfRat B.init B.init_nonneg B.init_sum).map fun q => (q, none)

/-- **Letter-recording MDP of a rational probabilistic Büchi automaton.** For a rational
probabilistic Büchi automaton $B = (Q, \Lambda, \delta, \mu, F)$ with nonempty alphabet and a state
$q_0$, the Markov decision process with states $Q \times (\Lambda \cup \{\bot\})$, here
`Q × Option Λ` with `none` for $\bot$, actions $\Lambda$, initial state $(q_0, \bot)$, atomic
propositions $\Lambda \cup \{f\}$, here `Option Λ` with `some α` for the letter proposition of
$\alpha$ and `none` for $f$, and:

* every action is enabled at every state, and action $\alpha$ at $(q, \eta)$ leads to $(q', \alpha)$
  with probability $\delta(q, \alpha, q')$ and to no state whose second component differs from
  $\alpha$;
* the label of $(q, \eta)$ contains the letter proposition of $\eta$ when $\eta \in \Lambda$,
  contains $f$ exactly when $q \in F$, and contains nothing else.

The source's letter-recording MDP has the initial distribution `letterRecordingInitial B` instead
of a single initial state; with $(q_0, \bot)$ as its single initial state it is this MDP.

Source: R. Dimitrova, B. Finkbeiner and H. Torfah, *Probabilistic Hyperproperties of Markov
Decision Processes*, arXiv:2005.03362v3, Section 3.6, proof of Theorem 1, pp. 13–14,
and Section 2.1, Definition 1 and the MDP $M_s$ with single initial state $s$ defined after it,
p. 4. -/
noncomputable def letterRecordingMDP [Fintype Λ] [Nonempty Λ] (B : RationalPBA Q Λ) (q₀ : Q) :
    MDP (Q × Option Λ) Λ (Option Λ) where
  initial := (q₀, none)
  transition s α :=
    some ((pmfOfRat (B.trans s.1 α) (B.trans_nonneg s.1 α) (B.trans_sum s.1 α)).map
      fun q' => (q', some α))
  label s := {a | (∃ α, a = some α ∧ s.2 = some α) ∨ (a = none ∧ s.1 ∈ B.accepting)}
  no_deadlocks _ := ⟨Classical.arbitrary Λ, _, rfl⟩

/-- The mass of `letterRecordingInitial B` at `(q, η)` is $\mu(q)$ when `η = none` and zero
otherwise. -/
theorem letterRecordingInitial_apply (B : RationalPBA Q Λ) (q : Q) (η : Option Λ) :
    B.letterRecordingInitial (q, η) = if η = none then ENNReal.ofReal (B.init q) else 0 := by
  classical
  rw [letterRecordingInitial, PMF.map_apply, tsum_fintype]
  by_cases hη : η = none
  · subst hη
    rw [Finset.sum_eq_single q]
    · simp [pmfOfRat_apply]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp [hη]

/-- The initial state of `letterRecordingMDP B q₀` is `(q₀, none)`. -/
theorem letterRecordingMDP_initial [Fintype Λ] [Nonempty Λ] (B : RationalPBA Q Λ) (q₀ : Q) :
    (B.letterRecordingMDP q₀).initial = (q₀, none) := by
  rw [letterRecordingMDP]

/-- Every action is enabled at every state of `letterRecordingMDP B q₀`. -/
theorem letterRecordingMDP_enabled [Fintype Λ] [Nonempty Λ] (B : RationalPBA Q Λ) (q₀ : Q)
    (s : Q × Option Λ) (α : Λ) : Enabled (B.letterRecordingMDP q₀) s α := by
  rw [Enabled, letterRecordingMDP]
  exact ⟨_, rfl⟩

/-- In `letterRecordingMDP B q₀`, action `α` leads from `(q, η)` to `(q', η')` with weight
$\delta(q, \alpha, q')$ when `η' = some α` and with weight zero otherwise. -/
theorem letterRecordingMDP_weight [Fintype Λ] [Nonempty Λ] [DecidableEq Λ] (B : RationalPBA Q Λ)
    (q₀ : Q) (q : Q)
    (η : Option Λ) (α : Λ) (q' : Q) (η' : Option Λ) :
    weight (B.letterRecordingMDP q₀) (q, η) α (q', η') =
      if η' = some α then ENNReal.ofReal (B.trans q α q') else 0 := by
  classical
  rw [weight_of_transition_eq_some rfl, PMF.map_apply, tsum_fintype]
  by_cases hη : η' = some α
  · subst hη
    rw [Finset.sum_eq_single q']
    · simp [pmfOfRat_apply]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp [hη]

/-- The label of `(q, η)` in `letterRecordingMDP B q₀` contains `some α` exactly when `η = some α`,
and contains `none` exactly when `q` is accepting. -/
theorem mem_letterRecordingMDP_label [Fintype Λ] [Nonempty Λ] (B : RationalPBA Q Λ) (q₀ : Q) (q : Q)
    (η a : Option Λ) :
    a ∈ (B.letterRecordingMDP q₀).label (q, η) ↔
      (∃ α, a = some α ∧ η = some α) ∨ (a = none ∧ q ∈ B.accepting) :=
  Iff.rfl

end RationalPBA

end Cslib.Probabilistic.LetterRecordingBuchiMDP
