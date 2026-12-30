/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.FiniteTransducerCode

/-!
# Synchronous subsequential relations and self-constructing automata

Synchronous subsequential relations on finite words, composition closures of relations and
self-constructing automata whose letters act by relations, in the sense of Wurm, for the word
transducers `Cslib.Automata.WordTransducer`. Infinite words are functions on `ℕ`.

## Main definitions

* `IsFinitePart`: the finite part $\eta(\bar x)$ of an infinite word.
* `IsLetterToLetter`, `IsInputTotal`, `omegaPairs`: letter-to-letter transducers, transducers
  total in the input, and the pairs of infinite words labelling an infinite run.
* `IsSynchronousSubsequential`, `relation`, `IsSyS`: synchronous subsequential transducers,
  their relations and the class SyS.
* `compose`, `compositionClosure`: compositions of relations and the closure
  $\{R_1, \dots, R_k\}^{\oplus}$.
* `SelfConstructingAutomaton`, with `wordAction`, `Accepts` and `Reaches`.
* `LetterCode`, `AutomatonCode`: the encoded inputs, with the alphabet
  $\Omega = \{0, \dots, n - 1\}$ given by its size, transducers given by
  `Cslib.Automata.WordTransducer.Code` and a finite accepting relation by the list of its pairs.

## References

* [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
  (Sections 2 and 3)][wurm2015synchronous]
-/

@[expose] public section

namespace Cslib.Automata.SynchronousSubsequential

/-- **Finite part of an infinite word.** Let $\square$ be a designated letter of an alphabet
$\Omega$. For an infinite word $\bar x \in \Omega^\omega$, $\eta(\bar x)$ is obtained by deleting
the maximal final segment $\square\square\square\cdots$ if $\bar x$ ends in one, keeping the
letters $\square$ before it. A finite word $u$ is the finite part $\eta(\bar x)$ of $\bar x$ when
$\bar x = u\,\square\square\square\cdots$ and $u$ does not end with $\square$; an infinite word
that does not end in $\square\square\square\cdots$ has no finite part.

Source: [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
(Sections 2 and 3)][wurm2015synchronous] (not read; unverified). -/
def IsFinitePart {Ω : Type*} (box : Ω) (x : ℕ → Ω) (u : List Ω) : Prop :=
  u.getLast? ≠ some box ∧ ∀ i, x i = u.getD i box

section Transducers

variable {Q A B : Type*} [Finite Q] [Finite A] [Finite B]

/-- **Letter-to-letter transducer.** A word transducer is $\varepsilon$-free and letter-to-letter
when every transition reads exactly one input letter and writes exactly one output letter.

Source: [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
(Sections 2 and 3)][wurm2015synchronous] (not read; unverified). -/
def IsLetterToLetter (T : WordTransducer Q A B) : Prop :=
  ∀ p l q, T.automaton.Tr p l q → ∃ (a : A) (b : B), l = (FreeMonoid.of a, FreeMonoid.of b)

/-- **Transducer total in the input.** A word transducer is total in the input when from every
state, for every input letter, some transition reads that letter and writes one output letter.

Source: [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
(Sections 2 and 3)][wurm2015synchronous] (not read; unverified). -/
def IsInputTotal (T : WordTransducer Q A B) : Prop :=
  ∀ (p : Q) (a : A), ∃ (b : B) (q : Q), T.automaton.Tr p (FreeMonoid.of a, FreeMonoid.of b) q

/-- **Pairs of infinite words of a transducer.** $L^\omega(T)$ is the set of pairs
$(a_1 a_2 \cdots, b_1 b_2 \cdots)$ of infinite words labelling an infinite run of $T$ from its
initial state: states $q_0, q_1, \dots$ with $q_0$ initial and, for every $i \ge 1$, a transition
from $q_{i-1}$ to $q_i$ reading $a_i$ and writing $b_i$. Final states play no role.

Source: [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
(Sections 2 and 3)][wurm2015synchronous] (not read; unverified). -/
def omegaPairs (T : WordTransducer Q A B) : Set ((ℕ → A) × (ℕ → B)) :=
  {p | ∃ s : ℕ → Q, s 0 ∈ T.automaton.start ∧
    ∀ i, T.automaton.Tr (s i) (FreeMonoid.of (p.1 i), FreeMonoid.of (p.2 i)) (s (i + 1))}

end Transducers

section SyS

variable {Ω : Type*} [Finite Ω] {Q : Type*} [Finite Q]

/-- **Synchronous subsequential transducer.** For a designated letter $\square$ of $\Omega$, a
transducer $T$ from $\Omega$ to $\Omega$ is synchronous subsequential when it is
$\varepsilon$-free, letter-to-letter and total in the input, and whenever
$(\bar w, \bar v) \in L^\omega(T)$ and $\eta(\bar w)$ is finite, $\eta(\bar v)$ is finite too.

Source: [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
(Sections 2 and 3)][wurm2015synchronous] (not read; unverified). -/
def IsSynchronousSubsequential (box : Ω) (T : WordTransducer Q Ω Ω) : Prop :=
  IsLetterToLetter T ∧ IsInputTotal T ∧
    ∀ p ∈ omegaPairs T, (∃ u, IsFinitePart box p.1 u) → ∃ v, IsFinitePart box p.2 v

/-- **Relation of a synchronous subsequential transducer.** For a designated letter $\square$,
the relation of a transducer $T$ from $\Omega$ to $\Omega$ is
$\{(\eta(\bar w), \eta(\bar v)) : (\bar w, \bar v) \in L^\omega(T),\ \eta(\bar w) \in \Omega^*\}$,
the pairs of finite parts of the pairs of $L^\omega(T)$ whose first word has a finite part.

Source: [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
(Sections 2 and 3)][wurm2015synchronous] (not read; unverified). -/
def relation (box : Ω) (T : WordTransducer Q Ω Ω) (x y : List Ω) : Prop :=
  ∃ p ∈ omegaPairs T, IsFinitePart box p.1 x ∧ IsFinitePart box p.2 y

/-- **The class SyS.** For a designated letter $\square$ of $\Omega$, a relation on finite words
over $\Omega$ lies in $\mathrm{SyS}$ when it is the relation of a synchronous subsequential
transducer from $\Omega$ to $\Omega$ with finitely many states.

Source: [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
(Sections 2 and 3)][wurm2015synchronous] (not read; unverified). -/
def IsSyS (box : Ω) (R : List Ω → List Ω → Prop) : Prop :=
  ∃ (n : ℕ) (T : WordTransducer (Fin n) Ω Ω), IsSynchronousSubsequential box T ∧ R = relation box T

end SyS

/-- **Composition of finitely many relations.** The composition of relations
$R_1, \dots, R_m$ on a type relates $x$ to $y$ when there are $x = z_0, z_1, \dots, z_m = y$
with $(z_{i-1}, z_i) \in R_i$ for every $i$; the empty composition is the identity.

Source: [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
(Sections 2 and 3)][wurm2015synchronous] (not read; unverified). -/
def compose {α : Type*} : List (α → α → Prop) → α → α → Prop
  | [], x, y => x = y
  | R :: Rs, x, y => ∃ z, R x z ∧ compose Rs z y

/-- **Composition closure.** For relations $R_1, \dots, R_k$, the closure
$\{R_1, \dots, R_k\}^{\oplus}$ is the union of all finite compositions of relations among
$R_1, \dots, R_k$, in any order and with repetitions, the empty composition being the identity.

Source: [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
(Sections 2 and 3)][wurm2015synchronous] (not read; unverified). -/
def compositionClosure {α : Type*} (Rs : List (α → α → Prop)) (x y : α) : Prop :=
  ∃ l : List (α → α → Prop), (∀ R ∈ l, R ∈ Rs) ∧ compose l x y

/-- **Self-constructing automaton.** A self-constructing automaton $\langle \Sigma, \phi, F
\rangle$ over finite words on $\Omega$ has an alphabet $\Sigma$, a map $\phi$ sending each
letter of $\Sigma$ to a relation on $\Omega^*$, and an accepting relation $F$ on $\Omega^*$.

Source: [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
(Sections 2 and 3)][wurm2015synchronous] (not read; unverified). -/
structure SelfConstructingAutomaton (S Ω : Type*) where
  /-- The relation $\phi(a)$ by which each letter $a$ acts. -/
  act : S → List Ω → List Ω → Prop
  /-- The accepting relation $F$. -/
  accepting : List Ω → List Ω → Prop

namespace SelfConstructingAutomaton

variable {S Ω : Type*}

/-- **Action of a word.** The map $\phi$ of a self-constructing automaton extends to words by
composition, with $\phi(\varepsilon)$ the identity: $\phi(a_1 \cdots a_m)$ is the composition of
$\phi(a_1), \dots, \phi(a_m)$, applied in this order.

Source: [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
(Sections 2 and 3)][wurm2015synchronous] (not read; unverified). -/
def wordAction (M : SelfConstructingAutomaton S Ω) (w : List S) : List Ω → List Ω → Prop :=
  compose (w.map M.act)

/-- **Accepted word.** A self-constructing automaton accepts a word $w \in \Sigma^*$ when
$\phi(w) \cap F \neq \emptyset$.

Source: [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
(Sections 2 and 3)][wurm2015synchronous] (not read; unverified). -/
def Accepts (M : SelfConstructingAutomaton S Ω) (w : List S) : Prop :=
  ∃ x y, M.wordAction w x y ∧ M.accepting x y

/-- **Reachability.** A pair $(x, y)$ of finite words is reachable by a self-constructing
automaton when $(x, y) \in \phi(w)$ for some word $w \in \Sigma^*$.

Source: [C. Wurm, *Synchronous subsequentiality and approximations to undecidable problems*
(Sections 2 and 3)][wurm2015synchronous] (not read; unverified). -/
def Reaches (M : SelfConstructingAutomaton S Ω) (x y : List Ω) : Prop :=
  ∃ w, M.wordAction w x y

end SelfConstructingAutomaton

/-- **Relation of an encoded transducer.** For the alphabet $\Omega = \{0, \dots, n - 1\}$ with
designated letter $\square = \mathrm{box} < n$, the relation on words of natural numbers of the
transducer that a code describes: it relates $x$ to $y$ when the code decodes to a transducer
$T$ from $\Omega$ to $\Omega$ and $x$, $y$ are the letter lists of words $x', y'$ over $\Omega$
with $(x', y')$ in the relation of $T$. The encoding is introduced here. -/
def codeRelation (n box : ℕ) (c : WordTransducer.Code) (x y : List ℕ) : Prop :=
  ∃ (hbox : box < n) (q : ℕ) (T : WordTransducer (Fin q) (Fin n) (Fin n)),
    WordTransducer.decode c = some ⟨q, n, n, T⟩ ∧ ∃ x' y' : List (Fin n),
      x = x'.map Fin.val ∧ y = y'.map Fin.val ∧ relation ⟨box, hbox⟩ T x' y'

/-- **Encoded synchronous subsequential transducer.** A code describes a synchronous
subsequential transducer over $\Omega = \{0, \dots, n - 1\}$ with designated letter
$\mathrm{box} < n$ when it decodes to a transducer from $\Omega$ to $\Omega$ that is synchronous
subsequential. The encoding is introduced here. -/
def IsSynchronousSubsequentialCode (n box : ℕ) (c : WordTransducer.Code) : Prop :=
  ∃ (hbox : box < n) (q : ℕ) (T : WordTransducer (Fin q) (Fin n) (Fin n)),
    WordTransducer.decode c = some ⟨q, n, n, T⟩ ∧ IsSynchronousSubsequential ⟨box, hbox⟩ T

/-- **Encoded letter relations.** The size $n$ of an alphabet $\Omega = \{0, \dots, n - 1\}$, a
designated letter $\square$, and the codes $c_1, \dots, c_k$ of transducers, in order. The
encoding is introduced here. -/
abbrev LetterCode := ℕ × ℕ × List WordTransducer.Code

namespace LetterCode

/-- **Relations of encoded letters.** The relations on words of natural numbers of the codes
$c_1, \dots, c_k$, in order. The encoding is introduced here. -/
def relations (L : LetterCode) : List (List ℕ → List ℕ → Prop) :=
  L.2.2.map (codeRelation L.1 L.2.1)

/-- **Valid encoded letter relations.** The designated letter lies in $\Omega$ and every code
describes a synchronous subsequential transducer over $\Omega$. The encoding is introduced
here. -/
def IsValid (L : LetterCode) : Prop :=
  L.2.1 < L.1 ∧ ∀ c ∈ L.2.2, IsSynchronousSubsequentialCode L.1 L.2.1 c

/-- **Self-constructing automaton of encoded letters.** The self-constructing automaton with
alphabet $\{0, \dots, k - 1\}$ whose letter $i$ acts by the relation of the code $c_{i+1}$, and
with the given accepting relation. The encoding is introduced here. -/
def toAutomaton (L : LetterCode) (F : List ℕ → List ℕ → Prop) :
    SelfConstructingAutomaton (Fin L.2.2.length) ℕ where
  act i := codeRelation L.1 L.2.1 L.2.2[i]
  accepting := F

end LetterCode

/-- **Encoded self-constructing automaton.** Encoded letter relations together with the list of
the pairs of a finite accepting relation. The encoding is introduced here. -/
abbrev AutomatonCode := LetterCode × List (List ℕ × List ℕ)

namespace AutomatonCode

/-- **Self-constructing automaton of an encoding.** The self-constructing automaton of the
encoded letter relations with the listed accepting pairs as accepting relation. The encoding is
introduced here. -/
def toAutomaton (M : AutomatonCode) : SelfConstructingAutomaton (Fin M.1.2.2.length) ℕ :=
  LetterCode.toAutomaton M.1 fun x y => (x, y) ∈ M.2

/-- **Valid encoded automaton.** The letter relations are valid and every accepting pair
consists of words over $\Omega$. The encoding is introduced here. -/
def IsValid (M : AutomatonCode) : Prop :=
  LetterCode.IsValid M.1 ∧ ∀ p ∈ M.2, (∀ a ∈ p.1, a < M.1.1) ∧ ∀ a ∈ p.2, a < M.1.1

/-- **Language of an encoded automaton.** The words of natural numbers whose letters, read in
$\{0, \dots, k - 1\}$, form a word that the self-constructing automaton of the encoding accepts.
The encoding is introduced here. -/
def language (M : AutomatonCode) : Set (List ℕ) :=
  {w | ∃ w' : List (Fin M.1.2.2.length), w = w'.map Fin.val ∧ (toAutomaton M).Accepts w'}

end AutomatonCode

end Cslib.Automata.SynchronousSubsequential
