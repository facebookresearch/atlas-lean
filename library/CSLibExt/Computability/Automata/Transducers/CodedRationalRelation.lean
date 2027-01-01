/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.FiniteTransducerCode

/-!
# Recognizable subsets and transducer codes over fixed alphabets

Two notions for decision problems on rational relations given by finite transducers:
recognizable subsets of a monoid (`IsRecognizable`), and the relation over fixed alphabets that a
code of a finite word-labelled transducer presents (`WordTransducer.CodesRelation`).
-/

@[expose] public section

namespace Cslib.Automata

/-- **Recognizable subset of a monoid.** A subset $X$ of a monoid $M$ is recognizable if there are
a finite monoid $N$ and a monoid homomorphism $\varphi : M \to N$ with
$X = \varphi^{-1}(\varphi(X))$, that is, $X$ is a union of fibres of $\varphi$.

This definition of recognizable subsets is introduced here; the page uses recognizable subsets of
$A^* \times B^*$ without defining them.

Source: the repository page
`graph/roadmap/TheoryOfComputation/automata-and-formal-languages/`
`regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/`
`undecidable-problems-for-rational-relations.md`. -/
def IsRecognizable {M : Type*} [Monoid M] (X : Set M) : Prop :=
  ∃ (N : Type) (_ : Monoid N), Finite N ∧ ∃ φ : M →* N, X = φ ⁻¹' (φ '' X)

namespace WordTransducer

/-- **Transducer codes over fixed alphabets.** A transducer code $c$ (`Code`) presents the relation
$R \subseteq A^* \times B^*$ over the fixed alphabets $A = \{0, \dots, a - 1\}$ and
$B = \{0, \dots, b - 1\}$ when it decodes (`decode`) to a finite word-labelled transducer with
input alphabet $A$ and output alphabet $B$ whose realized relation, the pairs $(x, y)$ with $y$ an
output of $x$ (`realized`), is $R$. A malformed code, or a code with other alphabet sizes, presents
no relation.

This coding of rational relations over fixed alphabets is introduced here.

Source: the repository page
`graph/roadmap/TheoryOfComputation/automata-and-formal-languages/`
`regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/`
`undecidable-problems-for-rational-relations.md`,
from `Code`, `decode` and `realized`. -/
def CodesRelation (a b : ℕ) (c : Code) (R : Set (FreeMonoid (Fin a) × FreeMonoid (Fin b))) :
    Prop :=
  ∃ (q : ℕ) (T : WordTransducer (Fin q) (Fin a) (Fin b)),
    decode c = some ⟨q, a, b, T⟩ ∧ R = {p | p.2 ∈ T.realized p.1}

end WordTransducer

end Cslib.Automata
