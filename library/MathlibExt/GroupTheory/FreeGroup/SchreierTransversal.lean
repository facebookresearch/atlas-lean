/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# Schreier transversals in free groups

A Schreier transversal for a subgroup $H$ of a free group $F$ with a fixed basis is a set of
reduced words over the basis and its inverses that meets every right coset of $H$ exactly once
and contains every prefix of each of its words.

## Main definitions

* `FreeGroupBasis.IsSchreierTransversal`: the property of being a Schreier transversal.

## Implementation notes

A word is a list of pairs `(i, s)`, the basis letter `b i` when `s = true` and its inverse when
`s = false`, as for `FreeGroup.mk`; the element of `F` it represents is
`b.repr.symm (FreeGroup.mk w)`. Reduced words are `FreeGroup.IsReduced`, and the right coset
`H g` is `MulOpposite.op g • (H : Set F)`.

## References

* [L. Ribes and B. Steinberg, *A Wreath Product Approach to Classical Subgroup Theorems*
  (§3.1)][ribes2008wreath]
-/

@[expose] public section

open scoped Pointwise

namespace FreeGroupBasis

variable {ι F : Type*} [Group F]

/-- **Schreier transversal for a subgroup of a free group.** Let $F$ be a group with a basis
$X = \{x_i\}_{i \in \iota}$, so that $F$ is free on $X$, and let $H \le F$ be a subgroup. A word
over $X^{\pm 1}$ is a finite list of letters, each $x_i$ or $x_i^{-1}$ for some $i \in \iota$; it
represents the product of its letters in $F$, and it is reduced when no letter stands next to its
inverse. A set $T$ of words over $X^{\pm 1}$ is a Schreier transversal for $H$ if every word in
$T$ is reduced, every right coset $Hg$ of $H$ contains the element represented by exactly one word
in $T$, and every prefix of a word in $T$, the empty word included, is in $T$.

Source: [L. Ribes and B. Steinberg, *A Wreath Product Approach to Classical Subgroup Theorems*
(§3.1, p. 7)][ribes2008wreath]. -/
structure IsSchreierTransversal (b : FreeGroupBasis ι F) (H : Subgroup F)
    (T : Set (List (ι × Bool))) : Prop where
  /-- Every word in $T$ is reduced. -/
  isReduced : ∀ w ∈ T, FreeGroup.IsReduced w
  /-- Every right coset $Hg$ contains the element represented by exactly one word in $T$. -/
  existsUnique_mem_rightCoset (g : F) :
    ∃! w, w ∈ T ∧ b.repr.symm (FreeGroup.mk w) ∈ MulOpposite.op g • (H : Set F)
  /-- Every prefix of a word in $T$ is in $T$. -/
  prefix_mem : ∀ w ∈ T, ∀ u, u <+: w → u ∈ T

end FreeGroupBasis
