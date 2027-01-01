/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import CSLibExt.Logics.S2S
public import Mathlib.Computability.DFA
public import Mathlib.Data.Set.Basic

/-!
# Tree automata on infinite trees

For a finite alphabet `A`, an infinite binary tree is a labelling of every node
of the full binary tree (`S2S.Node`, i.e. `List Bool`, with root `[]` and
successors `w ++ [false]` and `w ++ [true]`). A Muller tree automaton has a
finite state type `Q`, an initial state, a transition relation on
`Q × A × Q × Q`, and an accepting family of state sets. A run labels every node
with a state, starts in the initial state, and obeys the transition relation at
every node. Along an infinite path (`ωSequence Bool`, via `take`), the set of
states occurring infinitely often (`infOcc`) must belong to the accepting
family on every path for the run to be successful; the language is the set of
trees with a successful run. Büchi, Rabin and Streett automata replace the Muller
condition by another condition on every path: for Büchi, some accepting state
occurs infinitely often; for Rabin, there exists a pair whose first set is
visited infinitely often and whose second set only finitely often; for Streett,
every pair whose first set is visited infinitely often has its second set visited
infinitely often. A parity (Rabin chain) automaton has a chain
`E₁ ⊂ F₁ ⊂ … ⊂ Eₙ ⊂ Fₙ` with success on every path via some `In ∩ Eₖ = ∅` and
`In ∩ Fₖ ≠ ∅`; `IsIndexSuccessful` states the condition that the least index
occurring infinitely often is even (with `F₀ = ∅`). A set of trees is
recognizable if it is the language of a Muller tree automaton. Finiteness of `Q`
and `A` is built into the structures. "Finitely" and "infinitely often" refer to
visits along a path: Rabin pairs `(E, F)` follow the word convention (`E` visited
infinitely often, `F` finitely often), while the parity chain uses the opposite
roles (`Eₖ` finitely often, `Fₖ` infinitely often).

## References

* W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut für Informatik
  und Praktische Mathematik, Universität Kiel, May 1996 (preprint of the chapter in
  G. Rozenberg and A. Salomaa (eds.), Handbook of Formal Languages, vol. 3, Springer,
  1997): Section 2.1, Definitions 6.1 and 6.4.
-/

@[expose] public section

namespace Cslib.Logic.TreeAutomata

open Cslib.Logic.S2S

/-- Infinite (binary) tree over `A`: a map from `S2S.Node` (`{0,1}*`) to `A`.
`T^ω_A` is the type itself (all such maps). -/
abbrev Tree (A : Type*) := Node → A

/-- An infinite binary tree with labels in `A` is regular if some deterministic finite automaton
on bits has an output map from states to `A` such that, for each node `w`, its label is the
output of the state reached by reading `w` from the start state. At the root, the word is empty
and the label is the output of the start state. The accepting set plays no role.

Source: [W. Thomas, *Languages, Automata, and Logic*
(Bericht 9607, Definition 6.17)][thomas1996languages] (not read; unverified). -/
def Tree.IsRegular {A : Type*} (t : Tree A) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (B : DFA Bool Q) (output : Q → A),
    ∀ w : Node, t w = output (B.eval w)

/-- States occurring infinitely often along a path: `In(ρ|π)` via `infOcc`
of `n ↦ ρ (π.take n)`. -/
def infOnPath {Q : Type*} (ρ : Node → Q) (π : Cslib.ωSequence Bool) : Set Q :=
  (((fun n => ρ (π.take n)) : ℕ → Q) : Cslib.ωSequence Q).infOcc

/-- Muller tree automaton `(Q, A, q₀, Δ, ℱ)` with finite `Q` and `A`. -/
structure MullerTreeAutomaton (Q A : Type*) [Finite Q] [Finite A] where
  /-- The initial state `q₀`. -/
  initial : Q
  /-- The transition relation `Δ ⊆ Q × A × Q × Q`. -/
  trans : Set (Q × A × Q × Q)
  /-- The accepting family `ℱ ⊆ 2^Q`. -/
  accept : Set (Set Q)

namespace MullerTreeAutomaton

/-- Run on `t`: labels every node, starts in `q₀`, obeys `Δ` at every node. -/
def IsRun {Q A : Type*} [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) (t : Tree A) (ρ : Node → Q) : Prop :=
  ρ [] = M.initial ∧
    ∀ w : Node, (ρ w, t w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ M.trans

/-- Successful run: on every infinite path, `In` belongs to `ℱ`. -/
def IsSuccessful {Q A : Type*} [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) (ρ : Node → Q) : Prop :=
  ∀ π : Cslib.ωSequence Bool, infOnPath ρ π ∈ M.accept

/-- Accepted trees `T^ω(𝒜)`: trees with a successful run. -/
def language {Q A : Type*} [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) : Set (Tree A) :=
  {t | ∃ ρ, M.IsRun t ρ ∧ M.IsSuccessful ρ}

end MullerTreeAutomaton

/-- Büchi tree automaton with finite `Q` and `A`, an initial state, a transition relation on
`Q × A × Q × Q` and an accept set `F ⊆ Q`; a run is successful when on every path some state
of `F` occurs infinitely often. -/
structure BuchiTreeAutomaton (Q A : Type*) [Finite Q] [Finite A] where
  /-- The initial state. -/
  initial : Q
  /-- The transition relation. -/
  trans : Set (Q × A × Q × Q)
  /-- The accepting states. -/
  accept : Set Q

namespace BuchiTreeAutomaton

/-- Run of `B` on `t`: a labelling `ρ` of every node by a state, with the initial state at
the root, such that at every node `w` the state at `w`, the letter `t w`, and the states at the
left child `w ++ [false]` and the right child `w ++ [true]`, in that order, form a transition. -/
def IsRun {Q A : Type*} [Finite Q] [Finite A]
    (B : BuchiTreeAutomaton Q A) (t : Tree A) (ρ : Node → Q) : Prop :=
  ρ [] = B.initial ∧
    ∀ w : Node, (ρ w, t w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ B.trans

/-- Successful run: on every path, `In` meets the accept set. -/
def IsSuccessful {Q A : Type*} [Finite Q] [Finite A]
    (B : BuchiTreeAutomaton Q A) (ρ : Node → Q) : Prop :=
  ∀ π : Cslib.ωSequence Bool, (infOnPath ρ π ∩ B.accept).Nonempty

/-- The trees accepted by `B`: those `t` with one run of `B` on `t` that satisfies the Büchi
condition on every path. -/
def language {Q A : Type*} [Finite Q] [Finite A]
    (B : BuchiTreeAutomaton Q A) : Set (Tree A) :=
  {t | ∃ ρ, B.IsRun t ρ ∧ B.IsSuccessful ρ}

end BuchiTreeAutomaton

/-- Rabin tree automaton with finite `Q` and `A`, an initial state, a transition relation on
`Q × A × Q × Q` and a set of pairs `(E, F)`; a run is successful when for each path there exists a
pair such that some state of `E` occurs infinitely often on the path and no state of `F` does
(matching the word convention). Different paths may use different pairs. -/
structure RabinTreeAutomaton (Q A : Type*) [Finite Q] [Finite A] where
  /-- The initial state. -/
  initial : Q
  /-- The transition relation. -/
  trans : Set (Q × A × Q × Q)
  /-- The Rabin pairs. -/
  accept : Set (Set Q × Set Q)

namespace RabinTreeAutomaton

/-- Run of `R` on `t`: a labelling `ρ` of every node by a state, with the initial state at
the root, such that at every node `w` the state at `w`, the letter `t w`, and the states at the
left child `w ++ [false]` and the right child `w ++ [true]`, in that order, form a transition. -/
def IsRun {Q A : Type*} [Finite Q] [Finite A]
    (R : RabinTreeAutomaton Q A) (t : Tree A) (ρ : Node → Q) : Prop :=
  ρ [] = R.initial ∧
    ∀ w : Node, (ρ w, t w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ R.trans

/-- Successful run: on every path, some pair has `In` meeting `E` and
disjoint from `F`. -/
def IsSuccessful {Q A : Type*} [Finite Q] [Finite A]
    (R : RabinTreeAutomaton Q A) (ρ : Node → Q) : Prop :=
  ∀ π : Cslib.ωSequence Bool, ∃ p ∈ R.accept,
    (infOnPath ρ π ∩ p.1).Nonempty ∧ infOnPath ρ π ∩ p.2 = ∅

/-- The trees accepted by `R`: those `t` with one run of `R` on `t` that satisfies the Rabin
condition on every path. -/
def language {Q A : Type*} [Finite Q] [Finite A]
    (R : RabinTreeAutomaton Q A) : Set (Tree A) :=
  {t | ∃ ρ, R.IsRun t ρ ∧ R.IsSuccessful ρ}

end RabinTreeAutomaton

/-- Streett tree automaton with finite `Q` and `A`, an initial state, a transition relation on
`Q × A × Q × Q` and a set of pairs `(E, F)`; a run is successful when on every path every pair is
respected, that is, if some state of `E` occurs infinitely often on the path, then some state of
`F` does too. -/
structure StreettTreeAutomaton (Q A : Type*) [Finite Q] [Finite A] where
  /-- The initial state. -/
  initial : Q
  /-- The transition relation. -/
  trans : Set (Q × A × Q × Q)
  /-- The Streett pairs. -/
  accept : Set (Set Q × Set Q)

namespace StreettTreeAutomaton

/-- Run of `S` on `t`: a labelling `ρ` of every node by a state, with the initial state at
the root, such that at every node `w` the state at `w`, the letter `t w`, and the states at the
left child `w ++ [false]` and the right child `w ++ [true]`, in that order, form a transition. -/
def IsRun {Q A : Type*} [Finite Q] [Finite A]
    (S : StreettTreeAutomaton Q A) (t : Tree A) (ρ : Node → Q) : Prop :=
  ρ [] = S.initial ∧
    ∀ w : Node, (ρ w, t w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ S.trans

/-- Successful run: on every path, every pair with `In` meeting `E` also
meets `F`. -/
def IsSuccessful {Q A : Type*} [Finite Q] [Finite A]
    (S : StreettTreeAutomaton Q A) (ρ : Node → Q) : Prop :=
  ∀ π : Cslib.ωSequence Bool, ∀ p ∈ S.accept,
    (infOnPath ρ π ∩ p.1).Nonempty → (infOnPath ρ π ∩ p.2).Nonempty

/-- The trees accepted by `S`: those `t` with one run of `S` on `t` that satisfies the Streett
condition on every path. -/
def language {Q A : Type*} [Finite Q] [Finite A]
    (S : StreettTreeAutomaton Q A) : Set (Tree A) :=
  {t | ∃ ρ, S.IsRun t ρ ∧ S.IsSuccessful ρ}

end StreettTreeAutomaton

/-- Parity (Rabin chain) tree automaton with finite `Q` and `A`, an initial state, a transition
relation on `Q × A × Q × Q` and a chain `E₁ ⊂ F₁ ⊂ … ⊂ Eₙ ⊂ Fₙ`, with roles opposite to Rabin
pairs: a successful path visits the states of some `Eₖ` only finitely often and some state of
`Fₖ` infinitely often. -/
structure ParityTreeAutomaton (Q A : Type*) [Finite Q] [Finite A] where
  /-- The initial state. -/
  initial : Q
  /-- The transition relation. -/
  trans : Set (Q × A × Q × Q)
  /-- The length `n` of the chain. -/
  n : ℕ
  /-- The `E` sets of the chain. -/
  E : Fin n → Set Q
  /-- The `F` sets of the chain. -/
  F : Fin n → Set Q
  /-- Each `Eᵢ ⊂ Fᵢ`. -/
  chainEF : ∀ i, E i ⊂ F i
  /-- Each `Fᵢ ⊂ Eᵢ₊₁`. -/
  chainFE : ∀ (i : ℕ) (hi : i + 1 < n), F ⟨i, by omega⟩ ⊂ E ⟨i + 1, hi⟩

namespace ParityTreeAutomaton

/-- Run of `P` on `t`: a labelling `ρ` of every node by a state, with the initial state at
the root, such that at every node `w` the state at `w`, the letter `t w`, and the states at the
left child `w ++ [false]` and the right child `w ++ [true]`, in that order, form a transition. -/
def IsRun {Q A : Type*} [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (t : Tree A) (ρ : Node → Q) : Prop :=
  ρ [] = P.initial ∧
    ∀ w : Node, (ρ w, t w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ P.trans

/-- Successful run via the chain: on every path, some `k` has
`In ∩ Eₖ = ∅` and `In ∩ Fₖ ≠ ∅`. -/
def IsSuccessful {Q A : Type*} [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (ρ : Node → Q) : Prop :=
  ∀ π : Cslib.ωSequence Bool, ∃ k : Fin P.n,
    infOnPath ρ π ∩ P.E k = ∅ ∧ (infOnPath ρ π ∩ P.F k).Nonempty

/-- States of parity index `j` with `F₀ = ∅`: `Eᵢ\Fᵢ₋₁` indexed `2i-1`,
`Fᵢ\Eᵢ` indexed `2i`, outside `Fₙ` indexed `2n+1`. -/
def parityCell {Q A : Type*} [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (j : ℕ) : Set Q :=
  if j = 0 then ∅
  else if j = 2 * P.n + 1 then
    if h : 0 < P.n then Set.univ \ P.F ⟨P.n - 1, by omega⟩ else Set.univ
  else if j % 2 = 1 then
    let i := (j - 1) / 2
    if h : i < P.n then
      let Ei := P.E ⟨i, h⟩
      let Fprev : Set Q := if hi0 : i = 0 then ∅ else P.F ⟨i - 1, by omega⟩
      Ei \ Fprev
    else ∅
  else
    let i := j / 2 - 1
    if h : i < P.n then P.F ⟨i, h⟩ \ P.E ⟨i, h⟩ else ∅

/-- Successful run via the least index occurring infinitely often: on every path, the least
parity index of a state occurring infinitely often is even. -/
def IsIndexSuccessful {Q A : Type*} [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (ρ : Node → Q) : Prop :=
  ∀ π : Cslib.ωSequence Bool, ∃ i : ℕ,
    (infOnPath ρ π ∩ P.parityCell (2 * i)).Nonempty ∧
    ∀ (j : ℕ), j < 2 * i → infOnPath ρ π ∩ P.parityCell j = ∅

/-- The trees accepted by `P`: those `t` with one run of `P` on `t` that satisfies the chain
condition of `IsSuccessful` on every path. -/
def language {Q A : Type*} [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) : Set (Tree A) :=
  {t | ∃ ρ, P.IsRun t ρ ∧ P.IsSuccessful ρ}

end ParityTreeAutomaton

/-- Recognizable set of trees: the language of a Muller tree automaton. -/
def IsRecognizable {A : Type*} [Finite A] (K : Set (Tree A)) : Prop :=
  ∃ (Q : Type*) (_ : Finite Q) (M : MullerTreeAutomaton Q A), M.language = K

end Cslib.Logic.TreeAutomata
