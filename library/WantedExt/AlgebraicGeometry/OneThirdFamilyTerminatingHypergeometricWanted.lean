/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import MathlibExt.AlgebraicGeometry.EllipticCurve.OneThirdFamilyHasse

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace WantedExt.AlgebraicGeometry.OneThirdFamilyTerminatingHypergeometricWanted

/-- **The terminating hypergeometric polynomial of the one-third family.**
Let $p\ge 5$ be prime and put $m=\lfloor p/3\rfloor$. These hypotheses make $3$ and each
$n!$ for $0\le n<p$ invertible modulo $p$. Write $(a)_n=\prod_{i=0}^{n-1}(a+i)$, with
$(a)_0=1$. Truncate the sum
$$P_p(z)=\sum_{n=0}^{p-1}\frac{(1/3)_n(2/3)_n}{(n!)^2}z^n$$
as displayed, then reduce its rational coefficients modulo $p$. The resulting polynomial
has degree exactly $m$.

Form $Q_p(\lambda)=\lambda^m P_p(27/\lambda)$ by replacing each term $a_n z^n$ with
$a_n 27^n\lambda^{m-n}$, so the expression is defined also at $\lambda=0$. Let $h_p(\lambda)$
be the coefficient of $(wxy)^{p-1}$ in $(wy^2+\lambda wxy+\lambda^2w^2y-x^3)^{p-1}$.
Then in $\mathbb F_p[\lambda]$,
$$Q_p(\lambda)=\sum_{n=0}^{m}\frac{(3n)!}{(n!)^3}\lambda^{m-n},
\qquad h_p(\lambda)=\lambda^{p-1-m}Q_p(\lambda),$$
where the integer multinomial coefficients are reduced modulo $p$.

Source: Keenan Monks, *On supersingular elliptic curves and hypergeometric functions*,
Involve **5** (2012), no. 1, §1, p. 100 and proof of Theorem 1.1, pp. 104–106. -/
theorem_wanted oneThirdFamily_hypergeometric_degree_reciprocal_and_hasseCoeff
    {p : ℕ} [_hp : Fact p.Prime] (_hp5 : 5 ≤ p) :
    let m : ℕ := p / 3
    let poch (a : ℚ) (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, (a + (i : ℚ))
    let c (n : ℕ) : ℚ :=
      poch (1 / 3) n * poch (2 / 3) n / (Nat.factorial n : ℚ) ^ 2
    let lam : Polynomial (ZMod p) := Polynomial.X
    let P : Polynomial (ZMod p) :=
      ∑ n ∈ Finset.range p,
        Polynomial.C (((c n).num : ZMod p) / ((c n).den : ZMod p)) * lam ^ n
    let Q : Polynomial (ZMod p) :=
      ∑ n ∈ Finset.range (m + 1),
        Polynomial.C (P.coeff n * (27 : ZMod p) ^ n) * lam ^ (m - n)
    let w : MvPolynomial (Fin 3) (Polynomial (ZMod p)) := MvPolynomial.X 0
    let x : MvPolynomial (Fin 3) (Polynomial (ZMod p)) := MvPolynomial.X 1
    let y : MvPolynomial (Fin 3) (Polynomial (ZMod p)) := MvPolynomial.X 2
    let h : Polynomial (ZMod p) :=
      ((w * y ^ 2 + MvPolynomial.C lam * w * x * y +
          MvPolynomial.C (lam ^ 2) * w ^ 2 * y - x ^ 3) ^ (p - 1)).coeff
        (Finsupp.equivFunOnFinite.symm (fun _ : Fin 3 ↦ p - 1))
    P.degree = (m : WithBot ℕ) ∧
      Q = (∑ n ∈ Finset.range (m + 1),
        Polynomial.C (Nat.multinomial (Finset.univ : Finset (Fin 3)) (fun _ ↦ n) : ZMod p) *
          lam ^ (m - n)) ∧
      h = lam ^ (p - 1 - m) * Q

end WantedExt.AlgebraicGeometry.OneThirdFamilyTerminatingHypergeometricWanted
