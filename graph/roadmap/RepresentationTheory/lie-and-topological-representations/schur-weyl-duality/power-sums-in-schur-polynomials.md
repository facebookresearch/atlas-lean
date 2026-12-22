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

## Expansion

Attach the coefficient formula for the character of a Specht module (§5.15, Theorem 5.15.1).

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), authors’ book copy, §5.21, Proposition 5.21.1 and its proof, p. 131; for the coefficient form of the Frobenius formula, §5.15, Theorem 5.15.1, p. 118.
