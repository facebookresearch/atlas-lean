/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# The profinite distance on words

A monoid `M` separates two words `u` and `v` over an alphabet `A` when some morphism from `A^*`
onto `M` takes different values on them. The profinite distance of `u` and `v` is `2 ^ (-r)`,
where `r` is the least cardinality of a finite monoid separating them, and `0` when no finite
monoid separates them.

Source: J.-É. Pin, *Mathematical Foundations of Automata Theory*, lecture notes, version of
March 24, 2025, Section X.2.1.
-/

@[expose] public section

namespace Cslib.Language

/-- **Separating monoid.** A monoid `M` separates words `u` and `v` over `A` if some monoid
morphism from `A^*` onto `M` takes different values on `u` and `v`. The monoid need not be
finite. Here `A` may be any alphabet; Pin defines separation for a finite alphabet.

Source: J.-É. Pin, *Mathematical Foundations of Automata Theory*, lecture notes, version of
March 24, 2025, Section X.2.1. -/
def Separates (A M : Type*) [Monoid M] (u v : FreeMonoid A) : Prop :=
  ∃ φ : FreeMonoid A →* M, Function.Surjective φ ∧ φ u ≠ φ v

/-- **Sizes of separating monoids.** The natural numbers `n` such that some monoid structure on
an `n`-element set separates the words `u` and `v`. Every finite monoid of cardinality `n` is
isomorphic to a monoid structure on that set, so these are the cardinalities of the finite
monoids that separate `u` and `v`. Here `A` may be any alphabet; Pin defines these sizes for a
finite alphabet.

Source: J.-É. Pin, *Mathematical Foundations of Automata Theory*, lecture notes, version of
March 24, 2025, Section X.2.1 (the definition of `r`). -/
def separatingCards (A : Type*) (u v : FreeMonoid A) : Set ℕ :=
  { n : ℕ | ∃ _ : Monoid (Fin n), Separates A (Fin n) u v }

/-- **Profinite distance.** For words `u` and `v` over `A`, let `r(u, v)` be the least
cardinality of a finite monoid admitting a morphism from `A^*` onto it that takes different
values on `u` and `v`, and `r(u, v) = ∞` when there is no such monoid. The profinite distance
is `d(u, v) = 2 ^ (-r(u, v))`, read as `0` when `r(u, v) = ∞`. Here `A` may be any alphabet;
Pin defines `r` and `d` for a finite alphabet.

Source: J.-É. Pin, *Mathematical Foundations of Automata Theory*, lecture notes, version of
March 24, 2025, Section X.2.1 (the definitions of `r` and `d`). -/
noncomputable def profiniteDist (A : Type*) (u v : FreeMonoid A) : ℝ :=
  if separatingCards A u v = ∅ then 0
  else (1 / 2 : ℝ) ^ sInf (separatingCards A u v)

end Cslib.Language
