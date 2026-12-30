/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Alternating.FiniteWord
public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA

/-!
# Alternating automata on finite words and the regular languages

Every nondeterministic finite automaton has an alternating automaton with one more state and the
same language, every alternating automaton with state set $S$ has a nondeterministic automaton
with state set $2^S$ and the same language, and so the languages of alternating automata on
finite words are exactly the regular languages.

## Main results

* `Cslib.Automata.AlternatingFinite.nfa_alternating_regular`: the two translations and the
  characterization of the regular languages.
-/

namespace Cslib.Automata.AlternatingFinite

variable {α : Type*} [Fintype α] [Nonempty α]

/-- The level automaton of `A`: a state is a level of a run tree, a set of states of `A`, and a
transition on `a` goes from `T` to every set `T'` that satisfies the transition formula of each
state of `T` on `a`. -/
private def levels {S : Type*} [Fintype S] (A : AlternatingFinite S α) : NFA α (Set S) where
  step T a := {T' | ∀ q ∈ T, (A.step q a).Satisfies T'}
  start := {{A.start}}
  accept := {T | T ⊆ A.final}

-- From a set of levels, the level automaton accepts a word exactly when one of the levels holds
-- only states that accept the word.
private theorem mem_acceptsFrom_levels {S : Type*} [Fintype S] (A : AlternatingFinite S α)
    (w : List α) (𝒯 : Set (Set S)) :
    w ∈ A.levels.acceptsFrom 𝒯 ↔ ∃ T ∈ 𝒯, T ⊆ A.backward w := by
  induction w generalizing 𝒯 with
  | nil =>
    rw [NFA.nil_mem_acceptsFrom]
    rfl
  | cons a w ih =>
    rw [NFA.cons_mem_acceptsFrom, ih]
    constructor
    · rintro ⟨T', hT', hw⟩
      obtain ⟨T, hT, hstep⟩ := NFA.mem_stepSet.mp hT'
      exact ⟨T, hT, fun q hq => (A.step q a).mono hw (hstep q hq)⟩
    · rintro ⟨T, hT, hw⟩
      exact ⟨A.backward w, NFA.mem_stepSet.mpr ⟨T, hT, fun q hq => hw hq⟩, le_rfl⟩

private theorem accepts_levels {S : Type*} [Fintype S] (A : AlternatingFinite S α) :
    A.levels.accepts = A.language := by
  ext w
  change w ∈ A.levels.acceptsFrom A.levels.start ↔ _
  rw [mem_acceptsFrom_levels, mem_language_iff]
  constructor
  · rintro ⟨T, rfl, hT⟩
    exact hT rfl
  · intro h
    exact ⟨{A.start}, rfl, Set.singleton_subset_iff.mpr h⟩

/-- **Translations between alternating and nondeterministic automata on finite words.** Let
$\Sigma$ be a finite nonempty alphabet.

1. For every nondeterministic finite automaton with state set $Q$ there is an alternating
   automaton with state set $Q \cup \{\bot\}$, one more state, accepting the same language.
2. For every alternating automaton with finite state set $S$ there is a nondeterministic finite
   automaton with state set $2^S$ accepting the same language; its states are the levels of run
   trees.
3. A language over $\Sigma$ is regular exactly when some alternating automaton accepts it.

The first part is `Cslib.Automata.AlternatingFinite.language_ofNFA`. The second evaluates the
alternating automaton backwards with `Cslib.Automata.AlternatingFinite.mem_language_iff`. The third
combines the two with Mathlib's `NFA.toDFA_correct` and `DFA.toNFA_correct`.

Source: M. Y. Vardi, *An automata-theoretic approach to linear temporal logic*, Logics for
Concurrency: Structure versus Automata, Lecture Notes in Computer Science 1043 (1996)
(Propositions 15 and 16, numbered as in the author's posted version) (not read; unverified). -/
public theorem nfa_alternating_regular :
    (∀ (Q : Type*) [Fintype Q] (N : NFA α Q),
      ∃ A : AlternatingFinite (Option Q) α, A.language = N.accepts) ∧
    (∀ (S : Type*) [Fintype S] (A : AlternatingFinite S α),
      ∃ N : NFA α (Set S), N.accepts = A.language) ∧
    ∀ L : Language α, L.IsRegular ↔
      ∃ (S : Type) (_ : Fintype S) (A : AlternatingFinite S α), A.language = L := by
  refine ⟨fun Q _ N => ⟨ofNFA N, language_ofNFA N⟩, fun S _ A => ⟨A.levels, accepts_levels A⟩,
    fun L => ⟨?_, ?_⟩⟩
  · rintro ⟨σ, _, M, hM⟩
    exact ⟨Option σ, inferInstance, ofNFA M.toNFA, by rw [language_ofNFA, DFA.toNFA_correct, hM]⟩
  · rintro ⟨S, _, A, hA⟩
    classical
    exact ⟨Set (Set S), inferInstance, A.levels.toDFA,
      by rw [NFA.toDFA_correct, accepts_levels, hA]⟩

end Cslib.Automata.AlternatingFinite
