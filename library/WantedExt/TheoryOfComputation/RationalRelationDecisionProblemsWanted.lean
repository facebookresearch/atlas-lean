/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Transducers.CodedRationalRelation
public import CSLibExt.Computability.Decidability.Basic

/-!
# Decision problems for rational relations: stated results

Berstel's undecidable problems for rational relations, stated as a `theorem_wanted` over codes of
finite word-labelled transducers
(`CSLibExt.Computability.Automata.Transducers.FiniteTransducerCode`) and decidability by
multi-stack machines (`TM2Decidable`).
-/

@[expose] public section

namespace Cslib.Automata.WordTransducer

open Cslib.Decidability (TM2Decidable)

/-- **Undecidable problems for rational relations.** Let $A$ and $B$ be alphabets with at least two
letters each, here $A = \{0, \dots, a - 1\}$ and $B = \{0, \dots, b - 1\}$ with $a, b \ge 2$,
and let rational relations $X, Y \subseteq A^* \times B^*$ be given by codes of finite
word-labelled transducers (`CodesRelation`). It is undecidable by a multi-stack machine
(`TM2Decidable`) whether

1. $X \cap Y = \emptyset$;
2. $X \subseteq Y$;
3. $X = Y$;
4. $X = A^* \times B^*$;
5. $(A^* \times B^*) \setminus X$ is finite;
6. $X$ is a recognizable subset of $A^* \times B^*$ (`IsRecognizable`).

By contrast, it is decidable whether a given rational relation is empty and whether it is finite.

The coding of the input relations by transducer codes is introduced here: a code that is
malformed, or has other alphabet sizes, gets the answer no to each question.

Source: as stated on the repository page
`graph/roadmap/TheoryOfComputation/automata-and-formal-languages/`
`regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/`
`undecidable-problems-for-rational-relations.md`,
which credits J. Berstel, *Transductions and Context-Free Languages*, Teubner, 1979; electronic
edition of Chapters I–IV, 2007 (Theorem III.8.1 (Post's correspondence theorem), Proposition
III.8.2, Lemma III.8.3 and Theorem III.8.4 with its proof) (not read; unverified). -/
theorem_wanted rationalRelation_decisionProblems (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (¬ TM2Decidable fun c : Code × Code =>
      ∃ X Y, CodesRelation a b c.1 X ∧ CodesRelation a b c.2 Y ∧ X ∩ Y = ∅) ∧
    (¬ TM2Decidable fun c : Code × Code =>
      ∃ X Y, CodesRelation a b c.1 X ∧ CodesRelation a b c.2 Y ∧ X ⊆ Y) ∧
    (¬ TM2Decidable fun c : Code × Code =>
      ∃ X Y, CodesRelation a b c.1 X ∧ CodesRelation a b c.2 Y ∧ X = Y) ∧
    (¬ TM2Decidable fun c : Code => ∃ X, CodesRelation a b c X ∧ X = Set.univ) ∧
    (¬ TM2Decidable fun c : Code => ∃ X, CodesRelation a b c X ∧ Xᶜ.Finite) ∧
    (¬ TM2Decidable fun c : Code => ∃ X, CodesRelation a b c X ∧ IsRecognizable X) ∧
    (TM2Decidable fun c : Code => ∃ X, CodesRelation a b c X ∧ X = ∅) ∧
    TM2Decidable fun c : Code => ∃ X, CodesRelation a b c X ∧ X.Finite

end Cslib.Automata.WordTransducer
