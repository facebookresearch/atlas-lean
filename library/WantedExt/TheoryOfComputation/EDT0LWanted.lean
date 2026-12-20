/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.EDT0L
public import Mathlib.Computability.ContextFreeGrammar

/-!
# EDT0L languages and other language classes

`CSLibExt.Computability.Languages.EDT0L` defines `IsEDT0L` and its monoid variants.
There `mem_copySystem_language_iff` identifies the output of the copy system and
`isEDT0L_copy` establishes that the binary copy language is EDT0L. The targets here
concern non-context-freeness and the inclusion of rational subsets in the monoid variant.

## References

* [V. Diekert, *More Than 1700 Years of Word Equations* (pp. 3–4)][diekert2015wordequations]
  for finite control of endomorphisms.
-/

public section

namespace Cslib.Language.EDT0L

/-- **Target: the binary copy language is not context-free.** No context-free grammar generates
exactly the outputs of the copy system, namely the words $vv$ where $v$ ranges over all
binary words, including the empty word. There is no separator between the copies.

Source: [L. Ciobanu, V. Diekert and M. Elder, *Solution sets for equations over free groups
are EDT0L languages* (§1.3, Example 1, p. 5)][ciobanu2015edt0l]. -/
public theorem_wanted copySystem_not_isContextFree : ¬ copySystem.language.IsContextFree

/-- **Target: rational subsets are EDT0L.** Let $A$ be a finite generating subset of a monoid $M$,
so that evaluation of words over $A$ maps onto $M$. Suppose $L$ consists of the products of
labels along the accepting paths of a finite automaton over $M$. Then $L$ is the image under
evaluation of an EDT0L language over $A$ whose tables fix each terminal. The control must
send the start letter to a terminal word on every accepting path.

Source: [V. Diekert, A. Jeż, M. Kufleitner and A. Thumm, *Solutions of Word Equations over
Partially Commutative Structures* (§§2.4.3–2.4.4, Proposition 2 and the inclusion following
Definition 3, pp. 9–10)][diekert2026partiallycommutative]. -/
public theorem_wanted IsRationalSubset.isEDT0LSubset {M : Type} [Monoid M] {L : Set M}
    (hL : IsRationalSubset L) (A : Set M) [Finite A]
    (hA : Function.Surjective (FreeMonoid.lift (fun a : A => (a : M)))) :
    IsEDT0LSubset (FreeMonoid.lift (fun a : A => (a : M))) L

end Cslib.Language.EDT0L
