# Positive proportion of elliptic curves over Q of rank one

When all elliptic curves over $\mathbb{Q}$ are ordered by naive height, a positive proportion have Mordell–Weil rank $1$ and analytic rank $1$.

Represent every isomorphism class of elliptic curves over $\mathbb{Q}$ by its unique equation $E_{A, B} \colon y^2 = x^3 + Ax + B$ with $A, B \in \mathbb{Z}$, $4A^3 + 27B^2 \ne 0$, and no prime $p$ satisfying both $p^4 \mid A$ and $p^6 \mid B$. Let $\mathcal{E}(X)$ be the set of isomorphism classes with naive height $H(E_{A, B}) = \max(4|A|^3, 27B^2) < X$. Then a positive proportion of elliptic curves over $\mathbb{Q}$ have algebraic rank $1$ and analytic rank $1$:

$$
\liminf_{X \to \infty} \frac{|\{E \in \mathcal{E}(X) : \operatorname{rk} E(\mathbb{Q}) = \operatorname{ord}_{s = 1} L(E, s) = 1\}|}{|\mathcal{E}(X)|} > 0.
$$

## Expansion

Decompose the proof following Bhargava–Skinner (2014), §§2–5, which work at the prime $p = 5$. Write $E^{-39}$ for the quadratic twist of $E$ by $\mathbb{Q}(\sqrt{-39})$, a field in which $2$ and $5$ split and $7$ is inert.

- construction of a family $\mathcal{F}$ of elliptic curves over $\mathbb{Q}$ of positive density, defined by congruence conditions, such that for every $E \in \mathcal{F}$ the curves $E$ and $E^{-39}$ have opposite root numbers, so that exactly one curve of each pair has root number $-1$. Every $E \in \mathcal{F}$ has squarefree conductor prime to $39$ with at least two odd prime factors, good ordinary reduction at $5$, and irreducible $E[5]$, ramified at $7$; these are the hypotheses (a)–(c) of the two criteria in the next item;
- two criteria for rank one, from Skinner's $p$-adic converse to Gross–Zagier–Kolyvagin for primes $p \ge 5$ (Skinner, Theorem B; Bhargava–Skinner, Theorems 3 and 4). First: if $\dim_{\mathbb{F}_5} \operatorname{Sel}^{(5)}(E/\mathbb{Q}) = 1$ and a generator restricts, in $E(\mathbb{Q}_5)/5E(\mathbb{Q}_5)$, to a class outside the image of $E(\mathbb{Q}_5)[5]$, then $\operatorname{ord}_{s = 1} L(E, s) = 1$. Second: the same for $E^{-39}$ in place of $E$, if also $\operatorname{Sel}^{(5)}(E/\mathbb{Q}) = 0$. A nonzero restriction is not enough, because it may still lie in the image of the local $5$-torsion;
- the Bhargava–Shankar theorem that the $5$-Selmer group has average size $6$ (Bhargava–Skinner, Theorem 5), for $\mathcal{F}$ and for the family of its twists, combined with Dokchitser–Dokchitser $p$-parity at $p = 5$ (Theorem 6): since $E(\mathbb{Q})[5] = 0$, the $5$-Selmer dimension is odd for the curve of a pair with root number $-1$ and even for the other. Up to every height, root number $-1$ occurs for at least half of the curves in $\mathcal{F}$ or for at least half of their twists. In a family where it occurs for at least half, the average $6$ forces dimension $1$ for at least $19/20$ of the curves with root number $-1$, asymptotically. A merely positive proportion of root numbers $-1$ would not force any dimension $1$;
- equidistribution (Theorem 7): $\mathcal{F}$ splits into finitely many subfamilies, cut out by $5$-adic conditions, in each of which the groups $E(\mathbb{Q}_5)/5E(\mathbb{Q}_5)$ are identified with one another and the restrictions of the nontrivial $5$-Selmer elements are equidistributed; the same holds for the twists. Together with the average $6$ this bounds the number of curves whose $5$-Selmer group has dimension $1$ and restricts into the image of $E(\mathbb{Q}_5)[5]$. Counting both cases, asymptotically at least half of the curves $E \in \mathcal{F}$ satisfy the first criterion or the second (§5, Proposition 17). The twist multiplies the height by the constant $39^6$, so in either case a positive proportion of all elliptic curves has $\operatorname{ord}_{s = 1} L(E, s) = 1$;
- Gross–Zagier–Kolyvagin, which then gives $\operatorname{rk} E(\mathbb{Q}) = 1$ (and also $|\text{Ш}(E/\mathbb{Q})| < \infty$).

The $5$-Selmer average, the equidistribution theorem and Skinner's Theorem B have no page in this graph.

## Depends on

- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for $\operatorname{rk} E(\mathbb{Q}) = 1$
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for $\operatorname{ord}_{s=1} L(E, s) = 1$

## Proof depends on

- [Dokchitser–Dokchitser p-parity theorem for elliptic curves over Q](../l-function-and-parity/dokchitser-p-parity-theorem.md), for $5$-parity: $w(E) = -1$ forces odd $5^\infty$-Selmer corank, hence odd $\dim_{\mathbb{F}_5} \operatorname{Sel}^{(5)}(E/\mathbb{Q})$ when $E(\mathbb{Q})[5] = 0$
- [Gross–Zagier–Kolyvagin theorem for analytic rank at most one](../rank-zero-and-rank-one-bsd/gross-zagier-kolyvagin-rank-zero-and-sha.md), deducing $\operatorname{rk} E(\mathbb{Q}) = 1$ from $\operatorname{ord}_{s=1} L(E, s) = 1$

## Sources

- Manjul Bhargava and Christopher Skinner, *A positive proportion of elliptic curves over $\mathbb{Q}$ have rank one*, J. Ramanujan Math. Soc. 29 (2014), no. 2, 221–242, Theorem 1, and for the proof Theorems 3–7 and Proposition 17, in the numbering of the preprint [arXiv:1401.0233](https://arxiv.org/abs/1401.0233).
