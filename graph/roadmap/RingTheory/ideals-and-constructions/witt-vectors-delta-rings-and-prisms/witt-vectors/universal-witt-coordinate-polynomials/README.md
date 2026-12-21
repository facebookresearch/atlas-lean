# From ghost components to integral Witt coordinate polynomials

Fix a prime $p$, a set $I$ indexing the inputs, and an operation $\Phi\in\mathbb Z[T_i:i\in I]$. Give input $i$ independent coordinates $X_{i,j}$ for $j\ge0$, and let $W_n(Z)=\sum_{j=0}^n p^j Z_j^{p^{n-j}}$. There is exactly one sequence of polynomials $P_j$ with integer coefficients in the $X_{i,j}$ such that for every $n\ge0$,

$$W_n(P)=\Phi\big((W_n(X_i))_{i\in I}\big).$$

This is uniqueness as a polynomial family, not uniqueness from the numerical values of the ghosts in an arbitrary ring.

## Idea

In the $n$th equation all earlier coordinates have already appeared, and the new coordinate has coefficient $p^n$. This determines the family recursively over the rationals. Integrality of the resulting coefficients is what lets the same polynomials be evaluated over rings where dividing by $p$ is impossible.

Related reading: [Ghost components determine Witt vector coefficients](../coeff-eq-coeff-of-forall-ghost-component.md), [Ghost data compatible with a Frobenius lift come from a Witt vector](../exists-forall-ghost-component-eq-of-sub.md).

## Statements

- [Universal integral coordinates for a polynomial on ghosts](universal-integral-family.md)
- [Rational ghost polynomials determine a unique coordinate family](rational-coordinate-family.md) — first constructs the unique solution over the rationals.
- [The rational recursion isolates one output coordinate at a time](triangular-rational-recursion.md) — isolates the new coordinate after the earlier coordinates are known.
- [Integral inputs give integral coefficients in the rational construction](integral-comparison.md) — identifies the rational solution with the image of the integral one.
- [The ghost identity after changing the coefficient ring](ghost-identity-over-a-ring.md) — explains how the polynomial identity specializes to a coefficient ring.
- [Renaming the inputs commutes with integral coordinate construction](renaming-the-inputs.md) — shows that a change of input labels commutes with the operation.
- [The first input coordinates suffice to compute a given output coordinate](input-coordinates-needed.md) — bounds how far into each input a fixed output coordinate can look when there are finitely many labels.

## Sources

- J. Commelin and R. Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2 (23 December 2020), §4.2, equation (4.2.1), Lemma 4.2.2 and Theorem 4.2.3 on p. 6, and §5.1 on p. 8 for the specializations to addition and multiplication.
