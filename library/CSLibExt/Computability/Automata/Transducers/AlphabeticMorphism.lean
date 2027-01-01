/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Basic.Finite.Defs

/-!
# Alphabetic morphisms of free monoids

`Cslib.Automata.IsAlphabetic`: a morphism of free monoids that maps each letter to a letter or to
the empty word.
-/

@[expose] public section

namespace Cslib.Automata

/-- **Alphabetic morphism.** A morphism $\varphi : C^* \to A^*$ of free monoids is alphabetic when
it maps each letter to a letter or to the empty word: $\varphi(c)$ has length at most $1$ for every
letter $c \in C$. The alphabets $C$ and $A$ are finite, as alphabets are in the page's setting;
the condition does not use their finiteness.

Source: as defined on the repository page
`graph/roadmap/TheoryOfComputation/automata-and-formal-languages/`
`regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/`
`nivat-s-theorem.md`,
which credits J. Berstel, *Transductions and Context-Free Languages*, Teubner, 1979; electronic
edition of Chapters I–IV, 2007 (Theorem III.3.2 (rational relations) and Theorem III.4.1
(rational transductions)) (not read; unverified). -/
def IsAlphabetic {C A : Type*} [_hC : Finite C] [_hA : Finite A]
    (φ : FreeMonoid C →* FreeMonoid A) : Prop :=
  ∀ c, (φ (FreeMonoid.of c)).toList.length ≤ 1

end Cslib.Automata
