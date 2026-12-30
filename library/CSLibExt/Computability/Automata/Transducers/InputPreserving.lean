/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.RationalRelation
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Star.Free

/-!
# Antimorphic permutations and input-preserving transducers

A permutation of an alphabet extends to words either morphically, letter by letter, or
antimorphically, letter by letter followed by reversal; Watson–Crick complementation of DNA is
an antimorphic involution. A transducer is input-preserving for such a map `θ` if it can always
output `θ` of its input, and input-altering if it never can. Input-altering and input-preserving
transducers describe properties of languages.

## Main definitions

* `Cslib.Automata.morphicExtension`: the morphic extension of a letter map to words.
* `Cslib.Automata.antimorphicExtension`: the antimorphic extension of a letter map to words.
* `Cslib.Automata.WordTransducer.IsInputPreserving`: `θ`-input-preserving transducers.
* `Cslib.Automata.WordTransducer.IsInputAltering`: `θ`-input-altering transducers.
* `Cslib.Automata.WordTransducer.alteringProperty`: the property described by an input-altering
  transducer.
* `Cslib.Automata.WordTransducer.preservingProperty`: the property described by an
  input-preserving transducer.
-/

public section

namespace Cslib.Automata

variable {α : Type*}

/-- **Morphic permutation.** A map $\theta$ on the letters of an alphabet extends to words as the
monoid morphism `FreeMonoid.map θ`, with $\theta(uv) = \theta(u)\theta(v)$ for all words $u, v$
and agreeing with $\theta$ on letters: it replaces each letter $a$ of a word by $\theta(a)$. For a
permutation $\theta$ of the alphabet this is the morphic permutation.

Source: introduced here for any map on the letters of any alphabet; [L. Kari, S. Konstantinidis
and S. Kopecki, *Transducer descriptions of DNA code properties and undecidability of antimorphic
problems* (§2.1, numbered as in arXiv:1503.00035v1)][kari2018transducer] define it for a
permutation of $\{0, \dots, k-1\}$ (not read; unverified). -/
def morphicExtension (θ : α → α) (w : FreeMonoid α) : FreeMonoid α :=
  FreeMonoid.map θ w

/-- **Antimorphic permutation.** A map $\theta$ on the letters of an alphabet extends to words as
`star (FreeMonoid.map θ w)`, where `star` reverses a word of the free monoid: it replaces each
letter $a$ of a word by $\theta(a)$ and reverses the result, so that
$\theta(uv) = \theta(v)\theta(u)$ for all words $u, v$ and it agrees with $\theta$ on letters.
For a permutation $\theta$ of the alphabet this is the antimorphic permutation. The antimorphic
extension of the identity is the mirror image.

Source: introduced here for any map on the letters of any alphabet; [L. Kari, S. Konstantinidis
and S. Kopecki, *Transducer descriptions of DNA code properties and undecidability of antimorphic
problems* (§2.1, numbered as in arXiv:1503.00035v1)][kari2018transducer] define it for a
permutation of $\{0, \dots, k-1\}$ (not read; unverified). -/
def antimorphicExtension (θ : α → α) (w : FreeMonoid α) : FreeMonoid α :=
  star (FreeMonoid.map θ w)

namespace WordTransducer

variable {Q A : Type*} [Finite Q] [Finite A]

/-- **$\theta$-input-preserving transducer.** Let $t$ be a transducer whose input and output
alphabet is $A$, and let $\theta$ map words over $A$ to words over $A$. The transducer is
$\theta$-input-preserving if $\theta(w) \in t(w)$ for every nonempty word $w$, where $t(w)$ is
the set of outputs that $t$ realizes on input $w$. For $\theta$ the identity these are the
classical input-preserving transducers.

Source: introduced here for any map $\theta$ on words and for the transducers of
`Cslib.Automata.WordTransducer`, which have exactly one initial state; [L. Kari, S. Konstantinidis
and S. Kopecki, *Transducer descriptions of DNA code properties and undecidability of
antimorphic problems* (§2.2, Definition 2, numbered as in arXiv:1503.00035v1)][kari2018transducer]
define it for $\theta$ a morphic or antimorphic permutation and for transducers with a set of
initial states (not read; unverified). -/
def IsInputPreserving (t : WordTransducer Q A A) (θ : FreeMonoid A → FreeMonoid A) : Prop :=
  ∀ w : FreeMonoid A, w ≠ 1 → θ w ∈ t.realized w

/-- **$\theta$-input-altering transducer.** Let $t$ be a transducer whose input and output
alphabet is $A$, and let $\theta$ map words over $A$ to words over $A$. The transducer is
$\theta$-input-altering if $\theta(w) \notin t(w)$ for every nonempty word $w$, where $t(w)$ is
the set of outputs that $t$ realizes on input $w$. For $\theta$ the identity these are the
classical input-altering transducers.

Source: introduced here for any map $\theta$ on words and for the transducers of
`Cslib.Automata.WordTransducer`, which have exactly one initial state; [L. Kari, S. Konstantinidis
and S. Kopecki, *Transducer descriptions of DNA code properties and undecidability of
antimorphic problems* (§2.2, Definition 2, numbered as in arXiv:1503.00035v1)][kari2018transducer]
define it for $\theta$ a morphic or antimorphic permutation and for transducers with a set of
initial states (not read; unverified). -/
def IsInputAltering (t : WordTransducer Q A A) (θ : FreeMonoid A → FreeMonoid A) : Prop :=
  ∀ w : FreeMonoid A, w ≠ 1 → θ w ∉ t.realized w

/-- **Property described by an input-altering transducer.** A transducer $t$ whose input and
output alphabet is $A$ describes the property of the languages $L$ over $A$ with
$t(L) \cap L = \emptyset$, where $t(L)$ is the set of outputs that $t$ realizes on inputs from
$L$.

Source: introduced here for every transducer of `Cslib.Automata.WordTransducer`, which has exactly
one initial state; [L. Kari, S. Konstantinidis and S. Kopecki, *Transducer descriptions of DNA
code properties and undecidability of antimorphic problems* (§2.2, numbered as in
arXiv:1503.00035v1)][kari2018transducer] define it for input-altering transducers with a set of
initial states (not read; unverified). -/
def alteringProperty (t : WordTransducer Q A A) : Set (Set (FreeMonoid A)) :=
  {L | (⋃ u ∈ L, t.realized u) ∩ L = ∅}

/-- **Property described by an input-preserving transducer.** A transducer $t$ whose input and
output alphabet is $A$ describes the property of the languages $L$ over $A$ in which no word is
mapped by $t$ to a different word of $L$: $w \notin t(L \setminus \{w\})$ for every $w \in L$,
where $t(L \setminus \{w\})$ is the set of outputs that $t$ realizes on inputs from
$L \setminus \{w\}$.

Source: introduced here for every transducer of `Cslib.Automata.WordTransducer`, which has exactly
one initial state; [L. Kari, S. Konstantinidis and S. Kopecki, *Transducer descriptions of DNA
code properties and undecidability of antimorphic problems* (§2.2, numbered as in
arXiv:1503.00035v1)][kari2018transducer] define it for input-preserving transducers with a set of
initial states (not read; unverified). -/
def preservingProperty (t : WordTransducer Q A A) : Set (Set (FreeMonoid A)) :=
  {L | ∀ w ∈ L, w ∉ ⋃ u ∈ L \ {w}, t.realized u}

end WordTransducer

end Cslib.Automata
