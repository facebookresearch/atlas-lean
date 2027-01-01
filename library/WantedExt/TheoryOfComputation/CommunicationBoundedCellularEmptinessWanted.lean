/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Languages.Slender
public import CSLibExt.Computability.Machines.EncodedCellularAcceptor
public import Mathlib.Data.Nat.Log

/-!
# Emptiness of real-time communication-bounded one-way cellular automata

Cellular automata with communication functions, their one-way run, real time and the classes
$\mathrm{SC}(f)$-OCA and $\mathrm{MC}(f)$-OCA are defined in
`CSLibExt.Computability.Machines.CellularAcceptor`, and their finite codes, by which an automaton
is given as the input of a multi-stack machine, in
`CSLibExt.Computability.Machines.EncodedCellularAcceptor`. Bounded languages,
$L \subseteq a_1^* \cdots a_k^*$ for distinct letters, are `Cslib.Language.IsDistinctLetterBounded`.
Being real time, communication bounded and accepting a bounded language are properties of the
automaton a code describes, so the problem is a promise problem: it is undecidable when no
predicate on codes that a multi-stack machine decides agrees with emptiness on every code with
these properties.

## Main statements

* `Cslib.Computability.EncodedCellularAcceptor.not_tm2Decidable_language_eq_zero`: emptiness is
  undecidable for real-time $\mathrm{SC}(n)$-OCA, and for real-time $\mathrm{MC}(\log n)$-OCA,
  accepting bounded languages.

## References

* [M. Kutrib and A. Malcher, *Bounded Languages Meet Cellular Automata with Sparse
  Communication* (Theorem 9)][kutrib2009boundedcellular]
-/

@[expose] public section

namespace Cslib.Computability.EncodedCellularAcceptor

open Cslib.Decidability Cslib.Language

/-- **Emptiness of real-time communication-bounded one-way cellular automata is undecidable.**
For an encoded cellular automaton $c$, let $M_c$ be the cellular automaton it describes, with
states $0, \dots, k$ and communication symbols in $\mathbb{N}$, and $L(M_c)$ the language $M_c$
accepts in its one-way run, in which the leftmost cell never receives $\#$ from the left. Then
both of the following hold.

1. No predicate $P$ on encoded cellular automata that a multi-stack machine decides satisfies
   $P(c) \iff L(M_c) = \emptyset$ for every $c$ such that $M_c$ is a real-time
   $\mathrm{SC}(n)$-OCA, that is, $b_r$ is constantly $\bot$ and, in the one-way run, $M_c$ has
   time complexity $t(n) = n$ and is sum communication bounded by some $g \in O(n)$, and such that
   $L(M_c)$ is letter-bounded with distinct letters.
2. No predicate $P$ on encoded cellular automata that a multi-stack machine decides satisfies
   $P(c) \iff L(M_c) = \emptyset$ for every $c$ such that $M_c$ is a real-time
   $\mathrm{MC}(\log n)$-OCA, that is, $b_r$ is constantly $\bot$ and, in the one-way run, $M_c$
   has time complexity $t(n) = n$ and is max communication bounded by some
   $g \in O(\lfloor \log_2 n \rfloor)$, and such that $L(M_c)$ is letter-bounded with distinct
   letters.

Source: [M. Kutrib and A. Malcher, *Bounded Languages Meet Cellular Automata with Sparse
Communication* (Theorem 9)][kutrib2009boundedcellular]. The finite codes of automata are chosen
here. -/
public theorem_wanted not_tm2Decidable_language_eq_zero :
    (¬ ∃ P : EncodedCellularAcceptor → Prop, TM2Decidable P ∧
      ∀ c : EncodedCellularAcceptor, c.toCellularAcceptor.IsSCOCA id id →
        IsDistinctLetterBounded (c.toCellularAcceptor.language true) →
          (P c ↔ c.toCellularAcceptor.language true = 0)) ∧
    (¬ ∃ P : EncodedCellularAcceptor → Prop, TM2Decidable P ∧
      ∀ c : EncodedCellularAcceptor, c.toCellularAcceptor.IsMCOCA id (Nat.log 2) →
        IsDistinctLetterBounded (c.toCellularAcceptor.language true) →
          (P c ↔ c.toCellularAcceptor.language true = 0))

end Cslib.Computability.EncodedCellularAcceptor
