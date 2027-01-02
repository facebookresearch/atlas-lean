/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.ObservationConsistencyUndecidable
public import Mathlib.Computability.DFA

/-!
# Observation tables

An observation table $(S, E, T)$ over an alphabet $\alpha$ consists of a nonempty finite
prefix-closed set $S$ of words, a nonempty finite suffix-closed set $E$ of words and a function
$T : (S \cup S\alpha)E \to \{0, 1\}$ (`ObservationTable`). It records observations of a regular
language $U$ when $T$ is the indicator function of $U$ on its domain
(`ObservationTable.RecordsObservationsOf`).

## References

* [D. Angluin, *Learning regular sets from queries and counterexamples* (§2.1,
  pp. 90–91)][angluin1987learning] (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.ExactLearning

open Cslib.SupervisoryControl.ObservationConsistency (IsPrefixClosed)

/-- **Observation table.** For a finite alphabet $\alpha$, with $\alpha^*$ the set of finite
words over $\alpha$, an observation table $(S, E, T)$ consists of a nonempty finite set
$S \subseteq \alpha^*$ closed under prefixes (`IsPrefixClosed`), a nonempty finite set
$E \subseteq \alpha^*$ closed under suffixes ($xy \in E$ implies $y \in E$), and a function
$T : (S \cup S\alpha)E \to \{0, 1\}$. Here juxtaposition denotes concatenation, also applied
pairwise to sets of words, and a letter is a word of length one.

Allowing an alphabet that is not finite is introduced here; the finite alphabets above are the
intended ones.

Conventions: words are lists (`List α`), with the empty list as the empty word, so
$(S \cup S\alpha)E$ is the set of concatenations $ue$ with $e \in E$ and either $u \in S$ or
$u = sa$ for some $s \in S$ and letter $a$; the finite sets $S$ and $E$ are `Finset`s; the
values $1$ and $0$ of $T$ are `true` and `false`.

Source: as defined on the repository page
`graph/roadmap/ComputerScience/machine-learning/pac-learning/exact-learning-from-queries/`
`observation-table.md`, which credits [D. Angluin, *Learning regular sets from queries and
counterexamples* (§2.1, pp. 90–91)][angluin1987learning] (not read; unverified). -/
structure ObservationTable (α : Type*) where
  /-- The finite set $S$ of words (nonempty, closed under prefixes). -/
  S : Finset (List α)
  /-- The finite set $E$ of words (nonempty, closed under suffixes). -/
  E : Finset (List α)
  /-- The set $S$ is nonempty. -/
  S_nonempty : S.Nonempty
  /-- The set $S$ is closed under prefixes. -/
  S_isPrefixClosed : IsPrefixClosed (S : Set (List α))
  /-- The set $E$ is nonempty. -/
  E_nonempty : E.Nonempty
  /-- The set $E$ is closed under suffixes. -/
  E_suffixClosed : ∀ x y : List α, x ++ y ∈ E → y ∈ E
  /-- The entries: a value in $\{0, 1\}$ for each word $ue$ with $e \in E$ and either $u \in S$
  or $u = sa$ for some $s \in S$ and letter $a$. -/
  T : {w : List α // ∃ u e, (u ∈ S ∨ ∃ s ∈ S, ∃ a : α, u = s ++ [a]) ∧ e ∈ E ∧ w = u ++ e} →
    Bool

/-- **Observation table recording a regular language.** For a finite alphabet $\alpha$, an
observation table $(S, E, T)$ over $\alpha$ records observations of a language
$U \subseteq \alpha^*$ when $U$ is regular (`Language.IsRegular`) and, for each word $w$ in the
domain $(S \cup S\alpha)E$ of $T$, $T(w) = 1$ if $w \in U$ and $T(w) = 0$ if $w \notin U$.

Allowing an alphabet that is not finite is introduced here; the finite alphabets above are the
intended ones.

Conventions: the values $1$ and $0$ of $T$ are `true` and `false`.

Source: as defined on the repository page
`graph/roadmap/ComputerScience/machine-learning/pac-learning/exact-learning-from-queries/`
`observation-table.md`, which credits [D. Angluin, *Learning regular sets from queries and
counterexamples* (§2.1, pp. 90–91)][angluin1987learning] (not read; unverified). -/
def ObservationTable.RecordsObservationsOf {α : Type*} (O : ObservationTable α)
    (U : Language α) : Prop :=
  U.IsRegular ∧ ∀ w, (O.T w = true ↔ w.1 ∈ U)

end Cslib.MachineLearning.ExactLearning
