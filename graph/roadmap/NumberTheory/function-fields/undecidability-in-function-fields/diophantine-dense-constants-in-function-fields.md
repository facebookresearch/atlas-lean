# Positive-rank elliptic curves and Diophantine dense constants in function fields

Let $k$ be a [field](../../../Algebra/rings-and-fields/field.md) of characteristic zero, and let $K$ be a finitely generated regular extension of $k$. Here $K = k$ is allowed.

1. There is an [elliptic curve](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md) $E_1$ over $\mathbb{Q}$ with the following properties:
   - $E_1(\mathbb{Q})$ is infinite, i.e. $E_1$ has positive [rank](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md) over $\mathbb{Q}$;
   - $E_1(K) = E_1(k)$.
2. Let $\Sigma$ be a finite, possibly empty, set of independent absolute values on $\mathbb{Q}$, and let $\mathbb{Q}_\Sigma = \prod_{v \in \Sigma} \mathbb{Q}_v$ be the $\Sigma$-completion of $\mathbb{Q}$, where $\mathbb{Q}_v$ is the completion of $\mathbb{Q}$ at $v$. Then there is a $\mathbb{Q}$-Diophantine subset $\mathcal{C}$ of $K$ such that $\mathcal{C} \subset k$ and $\mathcal{C} \cap \mathbb{Q}$ is dense in $\mathbb{Q}_\Sigma$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Elliptic curve in Weierstrass form over a field of characteristic not 2 or 3: the projective curve y^2 = x^3 + ax + b with 4a^3 + 27b^2 ≠ 0, with its point at infinity](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)

## Proof depends on

None.

## Expansion

- Prove that $K$ has a transcendence basis $(z_1, \dots, z_n)$ over $k$ such that $K$ is a regular extension of $k(z_1, \dots, z_{n-1})$ (proof of Lemma 11.1).
- Prove that an elliptic curve $E_0$ over $\mathbb{Q}$ admits a twist $E_1$ with $E_1(\mathbb{Q})$ infinite (proof of Lemma 11.1).
- Prove that the closure of $E_1(\mathbb{Q})$ in $E_1(\mathbb{Q}_\Sigma)$ contains a neighbourhood of the origin (proof of Lemma 11.1).

## Sources

- Laurent Moret-Bailly, *Elliptic curves and Hilbert's tenth problem for algebraic function fields over real and $p$-adic fields*, J. Reine Angew. Math. 587 (2005), 77–143, https://doi.org/10.1515/crll.2005.2005.587.77; Lemma 11.1 of arXiv:math/0409103v3.
