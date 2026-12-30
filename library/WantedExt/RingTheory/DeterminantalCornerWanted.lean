/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import MathlibExt.LinearAlgebra.ExteriorPower.DeterminantalIdeal

/-!
# A localization target for generic determinantal ideals
-/

namespace Matrix

/-- Let $K$ be a field, $m,n,r$ natural numbers with $r \leq \min(m,n)$, and $X,Y$ generic
matrices of respective sizes $(m+1)\times(n+1)$ and $m\times n$. Write $u_j$ for the last
row of $X$, $v_i$ for its last column above the corner, and $c$ for the corner entry.
The bound on $r$ restricts the statement to minor sizes that fit both matrices.
There is a $K$-algebra isomorphism from $K[X]$ localized at $c$ to $K[Y][u,v]$ localized
at $c$. It fixes the border variables and sends each interior entry
$X_{ij}$ to $Y_{ij}+u_jv_i c^{-1}$. It carries the extended ideal of $(r+1)$-minors of $X$
to the extended ideal of $r$-minors of $Y$.

The localization of the quotient of $K[X]$ by the first ideal at the image of $c$ is also
isomorphic over $K$ to the localization at $c$ of the polynomial ring in $u,v$ over the
quotient of $K[Y]$ by the second ideal. For $r=0$ the empty minor is $1$, and both localized
quotients are zero rings.

Source: [Winfried Bruns and Aldo Conca, *Gröbner bases and determinantal ideals*,
Commutative Algebra, Singularities and Computer Algebra (2003), 9–66
(arXiv:math/0302058v3, §1, Lemma 1.9) (not read; unverified)][brunsConca2003groebner]. -/
public theorem_wanted minorIdeal_localization_last_entry (K : Type*) [Field K]
    (m n r : ℕ) (_hr : r ≤ min m n) :
    let A := MvPolynomial (Fin (m + 1) × Fin (n + 1)) K
    let B := MvPolynomial (Fin m × Fin n) K
    let Border := Fin (n + 1) ⊕ Fin m
    let D := MvPolynomial Border B
    let X := mvPolynomialX (Fin (m + 1)) (Fin (n + 1)) K
    let Y := mvPolynomialX (Fin m) (Fin n) K
    let I := minorIdeal (r + 1) X
    let J := minorIdeal r Y
    let u : Fin (n + 1) → D := fun j ↦ MvPolynomial.X (Sum.inl j)
    let v : Fin m → D := fun i ↦ MvPolynomial.X (Sum.inr i)
    let c := X (Fin.last m) (Fin.last n)
    let d := u (Fin.last n)
    let ι := algebraMap A (Localization.Away c)
    let κ := algebraMap D (Localization.Away d)
    let η := κ.comp (MvPolynomial.C : B →+* D)
    (∃ e : Localization.Away c ≃ₐ[K] Localization.Away d,
      (∀ j, e (ι (X (Fin.last m) j)) = κ (u j)) ∧
      (∀ i : Fin m, e (ι (X i.castSucc (Fin.last n))) = κ (v i)) ∧
      (∀ (i : Fin m) (j : Fin n), e (ι (X i.castSucc j.castSucc)) =
        η (Y i j) + κ (u j.castSucc) * κ (v i) * IsLocalization.Away.invSelf d) ∧
      (I.map ι).map e.toRingEquiv.toRingHom = J.map η) ∧
    Nonempty (Localization.Away (Ideal.Quotient.mk I c) ≃ₐ[K]
      Localization.Away (MvPolynomial.X (Sum.inl (Fin.last n)) : MvPolynomial Border (B ⧸ J)))

end Matrix
