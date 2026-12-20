/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import MathlibExt.RingTheory.HomogeneousIdealQuotient

/-!
# Strong Lefschetz for two monomial powers

The rank of each multiplication map is measured in the ambient quotient, using the image
of the homogeneous component of its source degree.
-/

namespace MvPolynomial

/-- **Testing strong Lefschetz with the sum of the two variables.**
Let $K$ be a field of characteristic $p>2$, possibly finite, and let $a,b$ be integers
at least two. In $A=K[x,y]/(x^a,y^b)$ write $A_i$ for the image of the homogeneous
polynomials of total degree $i$, and use $x,y$ also for their residue classes.

The strong Lefschetz property means that there is a single $L\in A_1$ such that, for
all integers $i\ge 0$ and $m\ge 1$, multiplication by $L^m$ from $A_i$ to $A_{i+m}$
has image of dimension $\min(\dim_K A_i,\dim_K A_{i+m})$ over $K$. This includes
maps with a zero source or target, for which the required rank is zero.

Then $A$ has the strong Lefschetz property if and only if $L=x+y$ satisfies all these
rank conditions.

Source: [Lisa Nicklasson, *The strong Lefschetz property of monomial complete intersections
in two variables*, Collectanea Mathematica 69 (2018) (arXiv:1703.07970v1, Definition 2.1
and Theorem 2.2, p. 2) (not read; unverified)][nicklasson2017lefschetz]. -/
public theorem_wanted strongLefschetz_iff_X_add_X
    (K : Type*) [Field K] (p : ℕ) [CharP K p] (hp : 2 < p)
    (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    let x : MvPolynomial (Fin 2) K := X 0
    let y : MvPolynomial (Fin 2) K := X 1
    let I := Ideal.span {x ^ a, y ^ b}
    let A := Ideal.quotientGrading (homogeneousSubmodule (Fin 2) K) I
    let test := fun L : MvPolynomial (Fin 2) K ⧸ I =>
      ∀ i m : ℕ, 1 ≤ m →
        Module.rank K (LinearMap.range ((LinearMap.mulLeft K (L ^ m)).comp (A i).subtype)) =
          min (Module.rank K (A i)) (Module.rank K (A (i + m)))
    (∃ L ∈ A 1, test L) ↔ test (Ideal.Quotient.mk I (x + y))

end MvPolynomial
