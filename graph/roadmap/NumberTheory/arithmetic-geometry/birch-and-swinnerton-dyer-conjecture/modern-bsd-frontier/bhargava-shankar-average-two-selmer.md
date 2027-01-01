# Bhargava–Shankar theorem on the average size of 2-Selmer groups

When all elliptic curves $E_{A, B} \colon y^2 = x^3 + Ax + B$ over $\mathbb{Q}$ are ordered by naive height $H(E_{A, B}) = \max(4|A|^3, 27B^2)$, the average cardinality of the $2$-Selmer group is $3$, and the average Mordell–Weil rank is at most $3/2$.

Let $\mathcal{E}$ be the set of isomorphism classes of elliptic curves over $\mathbb{Q}$, each uniquely represented by a minimal short Weierstrass equation $E_{A, B} \colon y^2 = x^3 + Ax + B$ with $A, B \in \mathbb{Z}$, $4A^3 + 27B^2 \ne 0$, and no prime $p$ satisfying both $p^4 \mid A$ and $p^6 \mid B$. Define the naive height

$$
H(E_{A, B}) = \max\bigl(4|A|^3,\; 27B^2\bigr),
$$

and let $\mathcal{E}(X) = \{E \in \mathcal{E} : H(E) < X\}$. Then:

1. the average cardinality of the $2$-Selmer group equals $3$:

$$
\lim_{X \to \infty} \frac{1}{|\mathcal{E}(X)|} \sum_{E \in \mathcal{E}(X)} \bigl|\operatorname{Sel}^{(2)}(E/\mathbb{Q})\bigr| = 3;
$$

2. consequently, the average Mordell–Weil rank of elliptic curves over $\mathbb{Q}$ is bounded above by $\frac{3}{2}$:

$$
\limsup_{X \to \infty} \frac{1}{|\mathcal{E}(X)|} \sum_{E \in \mathcal{E}(X)} \operatorname{rk} E(\mathbb{Q}) \le \frac{3}{2}.
$$

## Expansion

Decompose the proof following Bhargava–Shankar (2015, *Ann. of Math.* 181, 191–242):

- Birch–Swinnerton-Dyer / Cremona–Fisher–Stoll parametrization of $2$-Selmer elements of $E_{A, B}$ by locally soluble $\mathrm{PGL}_2(\mathbb{Q})$-orbits of integral binary quartic forms with invariants $I = -48A$ and $J = -1728B$ (Bhargava–Shankar §3);
- geometry-of-numbers counting of irreducible $\mathrm{PGL}_2(\mathbb{Z})$-orbits of binary quartic forms in bounded-height fundamental domains via averaging and cutting off the cusp (§2);
- uniformity / squarefree-sieve tail estimates establishing the local solubility densities across all primes $p$ (§2.7 and §3);
- elementary inequality $2r \le 2^r \le |\operatorname{Sel}^{(2)}(E/\mathbb{Q})|$ with $r=\operatorname{rank} E(\mathbb Q)$, yielding the average rank bound $\le 3/2$.

## Depends on

- [Selmer Group](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/the-selmer-group-of-an-elliptic-curve/selmer-group.md), for the $2$-Selmer group $\operatorname{Sel}^{(2)}(E/\mathbb{Q})$
- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for the Mordell–Weil rank $\operatorname{rk} E(\mathbb{Q})$

## Proof depends on

- [Finiteness of the n-Selmer group of an elliptic curve](../mordell-weil-and-descent/finiteness-of-elliptic-selmer-group.md), ensuring $|\operatorname{Sel}^{(2)}(E/\mathbb{Q})|$ is finite for every curve
- [Weak Mordell–Weil theorem for elliptic curves](../mordell-weil-and-descent/weak-mordell-weil-theorem.md), giving $2^r \le |\operatorname{Sel}^{(2)}(E/\mathbb{Q})|$

## Sources

- Manjul Bhargava and Arul Shankar, [*Binary quartic forms having bounded invariants, and the boundedness of the average rank of elliptic curves*](https://doi.org/10.4007/annals.2015.181.1.3), Ann. of Math. 181 (2015), 191–242; Theorem 1.1 and Corollary 1.2, in the numbering of the preprint [arXiv:1006.1002](https://arxiv.org/abs/1006.1002).
