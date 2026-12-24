/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The Berlekamp subalgebra

For a finite field `K` with `q` elements and a polynomial `f ∈ K[X]`, the Berlekamp subalgebra of
`K[X]/(f)` consists of the elements fixed by the `q`-power map. Berlekamp's factoring algorithm
works in this subalgebra when `f` is monic and square-free of positive degree.

## Main definitions

* `FiniteField.berlekampSubalgebra`: the subalgebra of `AdjoinRoot f` on which the Frobenius
  `K`-algebra endomorphism `FiniteField.frobeniusAlgHom` agrees with the identity.

## Main statements

* `FiniteField.mem_berlekampSubalgebra_iff`: `z` lies in the Berlekamp subalgebra exactly when
  `z ^ Fintype.card K = z`.
-/

@[expose] public section

open Polynomial

namespace FiniteField

variable {K : Type*} [Field K] [Fintype K]

/-- **The Berlekamp subalgebra.** For a finite field $F$ with $q$ elements and any
$f \in F[X]$, write $E$ for the quotient $F[X]/(f)$. The Berlekamp subalgebra $B_f \subseteq E$ is
the subalgebra of the elements fixed by the $q$-power endomorphism of $E$:

$$B_f = \{z \in E : z^q = z\}.$$

It is the equalizer of the $q$-power endomorphism and the identity of $E$, both $F$-algebra maps.

Source: introduced here, for every $f \in F[X]$, as the Berlekamp subalgebra of
[V. Shoup, *A Computational Introduction to Number Theory and Algebra*
(§20.5, p. 538)][shoup2008ntb], which is defined there for a monic square-free $f$ of positive
degree. -/
noncomputable def berlekampSubalgebra (f : K[X]) : Subalgebra K (AdjoinRoot f) :=
  AlgHom.equalizer (frobeniusAlgHom K (AdjoinRoot f)) (AlgHom.id K (AdjoinRoot f))

/-- **Membership in the Berlekamp subalgebra.** For a finite field $F$ with $q$ elements and
$f \in F[X]$, an element $z$ of $F[X]/(f)$ lies in the Berlekamp subalgebra $B_f$ exactly when
$z^q = z$.

Source: derived here; for a monic square-free $f$ of positive degree, it is how
[V. Shoup, *A Computational Introduction to Number Theory and Algebra*
(§20.5, p. 538)][shoup2008ntb] describes the Berlekamp subalgebra. -/
theorem mem_berlekampSubalgebra_iff {f : K[X]} {z : AdjoinRoot f} :
    z ∈ berlekampSubalgebra f ↔ z ^ Fintype.card K = z :=
  Iff.rfl

end FiniteField
