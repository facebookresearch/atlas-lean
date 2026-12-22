# Expansion of a product of power sums in Schur polynomials

Let $\sigma\in S_n$ have $i_m$ cycles of length $m$ (including one-cycles), and let $x_1,\ldots,x_N$ be indeterminates. For a partition $\lambda$ of $n$ write $\chi^\lambda$ for the character of the complex Specht module of shape $\lambda$ and $\ell(\lambda)$ for its number of parts. Then

$$
\prod_{m\ge 1}\bigl(x_1^m+\cdots+x_N^m\bigr)^{i_m}
=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)\le N}}\chi^\lambda(\sigma)\,s_\lambda(x_1,\ldots,x_N).
$$

## Depends on

- [Full cycle type of a permutation of a finite set, fixed points included](../../../GroupTheory/permutation-groups/symmetric-groups/permutation-cycle-type.md)
- [Young's lattice](../../../Order/lattices-boolean-algebras/young-s-lattice/young-s-lattice.md)
- [Character of a representation](../../finite-group-representations/characters-of-representations/representation-character.md)
- [Specht Representation](../../../AlgebraicGeometry/algebraic-curves/stable-curves-and-their-moduli/moduli-of-curves/hurwitz-and-topological-recursion/jucys-murphy-elements-and-specht-modules/specht-representation.md)
- [The Schur polynomial as a quotient of alternants](schur-polynomial.md)

## Proof depends on

- [Frobenius character formula for the Specht modules](../../finite-group-representations/representations-of-symmetric-groups/frobenius-character-formula.md)

## Expansion

- Prove that the base alternant satisfies $D_0(x) = \Delta(x) = \prod_{1 \le j < k \le N} (x_j - x_k)$ (stated without proof in Etingof et al., 2024, Section 5.21, p. 131).
- Prove that the identity $\Delta(x) \prod_{m \ge 1} (x_1^m + \cdots + x_N^m)^{i_m} = \sum_{\lambda \vdash n,\, \ell(\lambda) \le N} \chi^\lambda(\sigma)\, D_\lambda(x)$ implies the Schur-polynomial identity (used without proof in Etingof et al., 2024, Section 5.21, proof of Proposition 5.21.1, p. 131).
- Prove that two homogeneous antisymmetric polynomials in $x_1, \dots, x_N$ of degree $n + \binom{N}{2}$ are equal if and only if they have the same coefficient of every monomial $x^{\mu + \rho}$ with $\rho = (N - 1, \dots, 1, 0)$ and $\mu$ a partition of $n$ with $\ell(\mu) \le N$ (stated without proof in Etingof et al., 2024, Section 5.21, proof of Proposition 5.21.1, p. 131).
- Prove that for every partition $\mu \vdash n$ with $\ell(\mu) \le N$, the coefficient of $x^{\mu + \rho}$ in $\Delta(x) \prod_{m \ge 1} (x_1^m + \cdots + x_N^m)^{i_m}$ equals $\chi^\mu(\sigma)$ ([Frobenius character formula for the Specht modules](../../finite-group-representations/representations-of-symmetric-groups/frobenius-character-formula.md)).
- Prove that for each partition $\lambda \vdash n$ with $\ell(\lambda) \le N$, the unique monomial in $D_\lambda(x)$ with strictly decreasing exponents is $x^{\lambda + \rho}$ with coefficient $1$ (Etingof et al., 2024, Section 5.21, proof of Proposition 5.21.1, p. 131).
- Prove that for every partition $\mu \vdash n$ with $\ell(\mu) \le N$, the coefficient of $x^{\mu + \rho}$ in $\sum_{\lambda \vdash n,\, \ell(\lambda) \le N} \chi^\lambda(\sigma)\, D_\lambda(x)$ equals $\chi^\mu(\sigma)$ (Etingof et al., 2024, Section 5.21, proof of Proposition 5.21.1, p. 131).

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), authors’ book copy, §5.21, Proposition 5.21.1 and its proof, p. 131; for the coefficient form of the Frobenius formula, §5.15, Theorem 5.15.1, p. 118.
