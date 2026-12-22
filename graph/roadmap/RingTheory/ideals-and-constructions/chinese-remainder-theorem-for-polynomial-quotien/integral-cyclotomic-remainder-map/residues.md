# Reduction modulo all cyclotomic factors over the integers

Fix a positive integer $n$. For every positive divisor $d$ of $n$, let $\Phi_d$ be the $d$th cyclotomic polynomial. The factorization $X^n-1=\prod_{d\mid n}\Phi_d(X)$ gives a map

$$\Psi_n:\mathbb Z[X]/(X^n-1)\longrightarrow\bigoplus_{d\mid n}\mathbb Z[X]/(\Phi_d),\qquad [f]\longmapsto ([f]\bmod\Phi_d)_{d\mid n}.$$

This map is injective, and its image has finite index in the **additive group** of the target. Write $G(n)$ for the finite abelian group obtained by taking that additive quotient. For $n=1$ the map is the identity on $\mathbb Z[X]/(X-1)$ and $G(1)$ is trivial.

Write $A_n$ for the integer matrix of $\Psi_n$ in the power bases: use $1,X,\ldots,X^{n-1}$ in the source and $1,X,\ldots,X^{\varphi(d)-1}$ in the summand for $d$, where $\varphi$ is Euler’s totient function.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [The cyclotomic polynomial $\Phi_n$ is monic of degree $\varphi(n)$ with integer coefficients](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial-monic-integer-coefficients.md)
- [$X^n - 1$ is the product of the cyclotomic polynomials $\Phi_d$ over the divisors $d$ of $n$](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/x-pow-sub-one-eq-prod-cyclotomic.md)

## Proof depends on

- [The index of a subgroup of full rank as a determinant](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/orders-in-number-fields/det-to-matrix-ne-zero-and-nat-card-quoti.md), applied to the image of the source power basis in the target, gives finiteness of the additive quotient and identifies its order with $|\det A_n|$.
- The setup in §1 (pp. 2–3) uses the distinct cyclotomic factors over the fraction field to obtain injectivity over the integers. The monic power bases make the source and target free abelian groups of the same rank, giving a finite additive cokernel.

## Expansion

Formalize the integral reduction map and its finite additive cokernel from Mahatab–Sampath, §1 (pp. 2–3).

## Related results

- [Chinese remainder theorem as an algebra isomorphism](../quotient-inf-alg-equiv-pi-quotient.md)
- [Universal factorization rings](https://github.com/facebookresearch/atlas-lean/blob/f5861ab4cc2345418a431bf9987f1606c836ef60/graph/roadmap/RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/universal-factorization-rings/README.md)

## Sources

- Kamalakshya Mahatab and Kannappan Sampath, [*Chinese remainder theorem for cyclotomic polynomials in $\mathbb Z[X]$*](https://doi.org/10.1016/j.jalgebra.2015.04.006), *Journal of Algebra* 435 (2015). Locators refer to [arXiv:1401.7696v3](https://arxiv.org/abs/1401.7696v3), the version read: §1, “Setup” and “Results”, pp. 2–3, including the power bases and $A_1=(1)$.
