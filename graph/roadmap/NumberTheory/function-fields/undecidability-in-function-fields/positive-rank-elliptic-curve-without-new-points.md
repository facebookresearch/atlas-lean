# Positive-rank elliptic curves over the rationals without new points in a regular extension

Let $k$ be a [field](../../../Algebra/rings-and-fields/field.md) of characteristic zero, and let $K$ be a finitely generated regular extension of $k$.

There is an [elliptic curve](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md) $E_1$ over $\mathbb{Q}$ with the following properties:

- $E_1$ has positive [rank](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md) over $\mathbb{Q}$;
- $E_1(K) = E_1(k)$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Elliptic curve in Weierstrass form over a field of characteristic not 2 or 3: the projective curve y^2 = x^3 + ax + b with 4a^3 + 27b^2 ≠ 0, with its point at infinity](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)

## Proof depends on

None.

## Expansion

- Define regular field extensions (used without definition in Moret-Bailly, Lemma 11.1).
- Prove that if $K$ is a finitely generated regular extension of a field $k$ of characteristic zero, of transcendence degree $n \ge 1$, then $K$ has a transcendence basis $(z_1, \dots, z_n)$ over $k$ such that $K$ is a regular extension of $k(z_1, \dots, z_{n-1})$ (Moret-Bailly, Section 2).
- Prove that every rational map from the projective line to an elliptic curve is constant (used without proof in Moret-Bailly, proof of Lemma 11.1).
- Prove that the elliptic curves over $k$ admitting a nonconstant $k$-morphism from a smooth projective geometrically connected curve $C$ over $k$ lie in finitely many isogeny classes over an algebraic closure of $k$ (used without proof in Moret-Bailly, proof of Lemma 11.1).
- Prove that every elliptic curve $E_0$ over $\mathbb{Q}$ has a quadratic twist $E_1$ over $\mathbb{Q}$ with $E_1(\mathbb{Q})$ infinite (Moret-Bailly, Section 8).

## Sources

- Laurent Moret-Bailly, *Elliptic curves and Hilbert's tenth problem for algebraic function fields over real and $p$-adic fields*, J. Reine Angew. Math. 587 (2005), 77–143, https://doi.org/10.1515/crll.2005.2005.587.77; arXiv:math/0409103v3, Lemma 11.1(i) and its proof.
