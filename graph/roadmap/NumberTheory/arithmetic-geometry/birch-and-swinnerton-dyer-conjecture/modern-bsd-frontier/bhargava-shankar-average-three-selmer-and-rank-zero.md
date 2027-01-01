# Bhargava–Shankar theorem on average 3-Selmer size and positive proportion of rank zero

When all elliptic curves over $\mathbb{Q}$ are ordered by naive height, the average size of the $3$-Selmer group is $4$, the average rank is at most $7/6$ (hence less than $1.17$), and a positive proportion of all elliptic curves over $\mathbb{Q}$ have Mordell–Weil rank $0$.

Let $\mathcal{E}$ be the set of isomorphism classes of elliptic curves over $\mathbb{Q}$, each represented by its unique equation $E_{A, B} \colon y^2 = x^3 + Ax + B$ with $A, B \in \mathbb{Z}$, $4A^3 + 27B^2 \ne 0$, and no prime $p$ satisfying both $p^4 \mid A$ and $p^6 \mid B$. Using the height $H(E_{A, B}) = \max(4|A|^3, 27B^2)$ of this equation and $\mathcal{E}(X) = \{E \in \mathcal{E} : H(E) < X\}$:

1. the average cardinality of the $3$-Selmer group equals $4$:

$$
\lim_{X \to \infty} \frac{1}{|\mathcal{E}(X)|} \sum_{E \in \mathcal{E}(X)} \bigl|\operatorname{Sel}^{(3)}(E/\mathbb{Q})\bigr| = 4;
$$

2. the average Mordell–Weil rank is bounded above by $\frac{7}{6}$ (less than $1.17$):

$$
\limsup_{X \to \infty} \frac{1}{|\mathcal{E}(X)|} \sum_{E \in \mathcal{E}(X)} \operatorname{rk} E(\mathbb{Q}) \le \frac{7}{6} < 1.17;
$$

3. a positive proportion of all elliptic curves over $\mathbb{Q}$ (ordered by $H$) have Mordell–Weil rank $0$:

$$
\liminf_{X \to \infty} \frac{|\{E \in \mathcal{E}(X) : \operatorname{rk} E(\mathbb{Q}) = 0\}|}{|\mathcal{E}(X)|} > 0.
$$

## Expansion

Decompose the proof following Bhargava–Shankar (2015, *Ann. of Math.* 181, 587–621):

- parametrization of $3$-Selmer elements of $E_{A, B}$ by locally soluble $\mathrm{PGL}_3(\mathbb{Q})$-orbits under the determinant-normalized action of integral ternary cubic forms with Aronhold invariants matching $(A, B)$ (Bhargava–Shankar §3);
- geometry-of-numbers counting of $\mathrm{SL}_3(\mathbb{Z})$-orbits in bounded-height fundamental domains and cusp estimates (§2);
- uniformity tail estimates for local solubility across congruence families;
- deduction of average rank $\le 7/6 < 1.17$ (Corollary 2) from the elementary inequality $6r - 3 \le 3^r$ valid for every integer $r \ge 0$ combined with $3^r \le |\operatorname{Sel}^{(3)}(E/\mathbb{Q})|$ and average $3$-Selmer size $4$;
- construction of a family $F$ of positive density, defined by congruence conditions, in which exactly half of the curves, ordered by $H$, have root number $+1$: twisting by $-1$ maps $F$ to itself, preserves $H$ and reverses the root number (§4.1);
- positive proportion of rank $0$ (Theorems 4 and 41): the average $3$-Selmer size $4$ holds for the whole family $F$ (Theorem 27), not separately for the curves with root number $+1$. Outside a set of density zero the curves have no rational point of order $3$, and then Dokchitser–Dokchitser $3$-parity says that $\dim_{\mathbb{F}_3} \operatorname{Sel}^{(3)}(E/\mathbb{Q})$ is even exactly when the root number is $+1$. The half with root number $-1$ has $3$-Selmer groups of size at least $3$, so the average size over the half with root number $+1$ is at most $2 \cdot 4 - 3 = 5$. There the size is $1$ or at least $9$, so at least half of these curves, a quarter of $F$, have trivial $3$-Selmer group and rank $0$.

## Depends on

- [Selmer Group](../../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/the-selmer-group-of-an-elliptic-curve/selmer-group.md), for the $3$-Selmer group $\operatorname{Sel}^{(3)}(E/\mathbb{Q})$
- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for $\operatorname{rk} E(\mathbb{Q})$

## Proof depends on

- [Finiteness of the n-Selmer group of an elliptic curve](../mordell-weil-and-descent/finiteness-of-elliptic-selmer-group.md), for finiteness of $\operatorname{Sel}^{(3)}(E/\mathbb{Q})$
- [Dokchitser–Dokchitser p-parity theorem for elliptic curves over Q](../l-function-and-parity/dokchitser-p-parity-theorem.md), for $3$-parity: the root number decides whether the $3$-Selmer dimension is even or odd when $E(\mathbb{Q})[3] = 0$

## Sources

- Manjul Bhargava and Arul Shankar, [*Ternary cubic forms having bounded invariants, and the existence of a positive proportion of elliptic curves having rank 0*](https://doi.org/10.4007/annals.2015.181.2.4), Ann. of Math. 181 (2015), 587–621; Theorem 1 (average $3$-Selmer size), Corollary 2 (average rank), Theorem 4 (positive proportion of rank $0$), Theorem 27 (average in families defined by congruence conditions) and §4.1 with Theorem 41 (proof for rank $0$), in the numbering of the preprint [arXiv:1007.0052](https://arxiv.org/abs/1007.0052).
