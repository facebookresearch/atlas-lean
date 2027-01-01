/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod

/-!
# Iterated products of a type

Sequences of a given length as nested pairs, for definitions by recursion on the length.
-/

@[expose] public section

universe u

/-- **Iterated product.** For a type $X$, a sequence of length $n + 1$ is a first entry of $X$ with
a sequence of length $n$; there is one sequence of length $0$. -/
@[reducible] def IteratedProd (X : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => X × IteratedProd X n

/-- **Sequences of a given length form a finite type.** For a finite type $X$ and every length $n$,
there are finitely many sequences of length $n$. -/
instance IteratedProd.instFintype {X : Type u} [Fintype X] : ∀ n, Fintype (IteratedProd X n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
    letI := IteratedProd.instFintype (X := X) n
    inferInstanceAs (Fintype (X × IteratedProd X n))
