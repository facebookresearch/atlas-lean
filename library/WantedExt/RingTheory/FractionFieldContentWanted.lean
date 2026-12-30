/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

open Polynomial

namespace WantedExt.RingTheory.FractionFieldContent

/-- Let $A$ be a unique factorization domain with fraction field $F$, and embed $A[X]$ in
$F[X]$ by mapping coefficients. Milne states that each $f \in F[X]$ admits an expression
$f = cg$ with $c \in F$ and $g \in A[X]$ primitive. In any other such expression $f = c'g'$,
one has $c' = uc$ for some unit $u$ of $A$. Moreover, $f \in A[X]$ if and only if $c \in A$.
The statement below includes $f = 0$, with $c = 0$.

Source: [J. S. Milne, *Fields and Galois Theory* (version 5.10, Chapter 9, Gauss's lemma,
p. 118, opening paragraph)][milne2022fields] (not read; unverified). -/
public theorem_wanted exists_primitive_decomposition
    (A : Type*) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F] (f : F[X]) :
    ∃ (c : F) (g : A[X]), g.IsPrimitive ∧ f = C c * g.map (algebraMap A F) ∧
      (∀ (c' : F) (g' : A[X]), g'.IsPrimitive → f = C c' * g'.map (algebraMap A F) →
        ∃ u : A, IsUnit u ∧ c' = algebraMap A F u * c) ∧
      (f ∈ (mapRingHom (algebraMap A F)).range ↔ c ∈ (algebraMap A F).range)

end WantedExt.RingTheory.FractionFieldContent
