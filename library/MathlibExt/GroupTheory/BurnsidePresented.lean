/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.PresentedGroup

/-!
# Groups finitely presented in a Burnside variety

The group with finitely many generators, a finite set of relators and the `n`-th powers of all
words as further relators.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BurnsideHigmanEmbeddingKourovka12Problem32Wanted

/-- **Groups finitely presented in a Burnside variety.** For natural numbers $n$ and $m$ and a
finite set $S$ of elements of the free group on $x_0, \dots, x_{m-1}$, this is the group with
generators $x_0, \dots, x_{m-1}$ and relators $S$ together with $w^n$ for every element $w$ of the
free group: the group finitely presented by $S$ in the Burnside variety $\mathfrak{B}_n$ of groups
of exponent $n$. -/
abbrev BurnsidePresented (n m : ℕ) (S : Finset (FreeGroup (Fin m))) : Type :=
  PresentedGroup ((S : Set (FreeGroup (Fin m))) ∪ Set.range fun w : FreeGroup (Fin m) => w ^ n)

end MathlibExt.GroupTheory.BurnsideHigmanEmbeddingKourovka12Problem32Wanted
