/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.RationalRelation

/-!
# Transducers reading at most one letter per transition

`Cslib.Automata.WordTransducer.ReadsAtMostOneLetter`: a word transducer each of whose
transitions reads at most one input letter, so that its transitions lie in
$Q \times (A \cup \{1\}) \times B^* \times Q$.
-/

@[expose] public section

namespace Cslib.Automata.WordTransducer

variable {Q A B : Type*} [Finite Q] [Finite A] [Finite B]

/-- **Transducer reading at most one letter.** For finite alphabets $A$ and $B$ and a finite set
of states $Q$, a word transducer (a finite automaton with one initial state whose transitions
carry labels $(u, v)$ with $u \in A^*$ and $v \in B^*$) reads at most one letter on each
transition when the input word $u$ of every transition label $(u, v)$ has length at most $1$;
its transitions then lie in $Q \times (A \cup \{1\}) \times B^* \times Q$, where $1$ is the
empty word.

Source: as defined on the repository page
`graph/roadmap/TheoryOfComputation/automata-and-formal-languages/`
`regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/`
`transducers-realize-exactly-the-rational-transductions.md`,
which credits J. Berstel, *Transductions and Context-Free Languages*, Teubner, 1979; electronic
edition of Chapters I–IV, 2007 (Theorem III.6.1 with its proof, the remark after the definition
of transducers crediting Elgot and Mezei (1965), and Corollary III.6.2) (not read; unverified). -/
def ReadsAtMostOneLetter (T : WordTransducer Q A B) : Prop :=
  ∀ p l q, T.automaton.Tr p l q → l.1.toList.length ≤ 1

end Cslib.Automata.WordTransducer
