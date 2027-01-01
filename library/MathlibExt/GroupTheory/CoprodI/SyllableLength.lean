/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.CoprodI

/-!
# Syllable length in a free product

Every element of a free product of groups `F₁ ∗ ⋯ ∗ F_m` is the product of exactly one reduced word:
a finite sequence of elements of the factors, called syllables, in which no syllable is an identity
and successive syllables come from different factors. The syllable length of the element is the
number of syllables.

## Main definitions

* `Monoid.CoprodI.syllableLength`: the syllable length of an element of a free product of finitely
  many groups.

## Implementation notes

The free product is `Monoid.CoprodI F` for a family `F` of groups indexed by `Fin m`, and the
reduced word of `g` is `Monoid.CoprodI.Word.equiv g`. As for `FreeGroup.norm`, the definition takes
the decidable equalities that this normal form needs; its value does not depend on them.

## References

* [R. Coulon and D. Gruber, *Small cancellation theory over Burnside groups* (§2.2,
  p. 9)][coulonGruber2019burnside] (not read; unverified)
-/

@[expose] public section

namespace Monoid.CoprodI

variable {m : ℕ} {F : Fin m → Type*} [∀ i, Group (F i)] [∀ i, DecidableEq (F i)]

/-- **Syllable length in a free product.** Let `F₁ ∗ ⋯ ∗ F_m` be a free product of groups. Every
element `g` of it is the product of exactly one reduced word `g₁ ⋯ g_ℓ`: each syllable `g_j` is an
element of one of the factors other than the identity, and successive syllables come from different
factors. The syllable length of `g` is `ℓ`. The identity has the empty reduced word and syllable
length `0`. Decidable equality in the factors is used only to find the reduced word.

Source: [R. Coulon and D. Gruber, *Small cancellation theory over Burnside groups* (§2.2,
p. 9)][coulonGruber2019burnside] (not read; unverified), for nonidentity elements. -/
def syllableLength (g : CoprodI F) : ℕ :=
  (Word.equiv g).toList.length

end Monoid.CoprodI
