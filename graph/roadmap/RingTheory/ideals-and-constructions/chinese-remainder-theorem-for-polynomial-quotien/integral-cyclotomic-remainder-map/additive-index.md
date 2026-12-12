# The index of integral cyclotomic reduction is a product of gcds

For $n\ge1$, let $G(n)$ be the additive cokernel of reduction from $\mathbb Z[X]/(X^n-1)$ to $\bigoplus_{d\mid n}\mathbb Z[X]/(\Phi_d)$, and let $A_n$ be the matrix in the power bases. Then

$$|G(n)|=|\det A_n|=\prod_{k=1}^n\gcd(k,n).$$

Equivalently, if $n=\prod_{j=1}^r p_j^{\alpha_j}$ with distinct primes $p_j$ and $\alpha_j\ge1$, then

$$|\det A_n|=\prod_{j=1}^r p_j^{\,n(1-p_j^{-\alpha_j})/(p_j-1)}.$$

At $n=1$ both expressions are $1$. The determinant in these order formulas is taken in absolute value.

## Depends on

- [Reduction modulo all cyclotomic factors over the integers](residues.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [The index of a subgroup of full rank as a determinant](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/orders-in-number-fields/det-to-matrix-ne-zero-and-nat-card-quoti.md), applied to the image of the source power basis in the target, gives finiteness of the additive quotient and identifies its order with $|\det A_n|$.
- [Coprime indices give a Kronecker product up to Smith equivalence](coprime-indices.md)
- [Smith entries of the cyclotomic remainder map at a prime power](prime-power-diagonal.md)
- The prime-power determinant computation is recorded in Remark 2.7, (2.7)–(2.8), p. 8. Remark 2.10, p. 9, compares prime exponents to obtain the gcd product from the prime-factor expression in Corollary 2.9.

## Expansion

Formalize the two formulas for the additive index in Mahatab–Sampath, Corollary 2.9 and Remark 2.10 (p. 9).

## Related results

- [Chinese remainder theorem as an algebra isomorphism](../quotient-inf-alg-equiv-pi-quotient.md)
- [Invariant factor decomposition of finite abelian groups](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md)

## Sources

- Kamalakshya Mahatab and Kannappan Sampath, [*Chinese remainder theorem for cyclotomic polynomials in $\mathbb Z[X]$*](https://doi.org/10.1016/j.jalgebra.2015.04.006), *Journal of Algebra* 435 (2015). Locators refer to [arXiv:1401.7696v3](https://arxiv.org/abs/1401.7696v3), the version read: §1, p. 3, for the order of $G(n)$; §2, Remark 2.7, p. 8, Corollary 2.9, (2.12), and Remark 2.10, (2.13), p. 9.
