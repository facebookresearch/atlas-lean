# A positive tent integral for signed measures of mass zero

For $u < v$ let $g_{u,v}(x) = v - x$ for $x \in [u, v]$ and $g_{u,v}(x) = 0$ otherwise. Let $\sigma$ be a nonzero finite signed Borel measure on $\mathbb R$ with $\sigma(\mathbb R) = 0$ and Hahn–Jordan decomposition $\sigma = \sigma^+ - \sigma^-$. Then there are $a \in \operatorname{spt}(\sigma^+)$ and $b > a$ with $\int g_{a,b}\,d\sigma > 0$.

## Depends on

- [Convex order and martingale transport plans for finite measures](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md)

## Proof depends on

- [Convex order and martingale transport plans for finite measures](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md)

## Proof

Let

$$F(u) = \int g_{u,u+1}\,d\sigma = \int_{[u, u+1]} (u + 1 - x)\,d\sigma(x).$$

By dominated convergence $F$ is left-continuous: as $u_n \uparrow u$, an atom at $u$ keeps a weight tending to $1$ and an atom at $u + 1$ a weight tending to $0$. Since $\int g_{u,u+1}(x)\,du = 1/2$ for every $x$, Fubini's theorem gives $\int F(u)\,du = \sigma(\mathbb R)/2 = 0$.

$F$ is not identically $0$. Suppose it were, and let $H(s) = \sigma(]-\infty, s])$, which tends to $0$ at $\pm\infty$ because $\sigma(\mathbb R) = 0$. Writing $u + 1 - x = \int_x^{u+1} ds$, $F(u) = \int_u^{u+1} (H(s) - H(u-))\,ds$, so $H(u-) = \int_u^{u+1} H(s)\,ds$ for every $u$. The right side is continuous in $u$, so $H$ has no jumps, $H$ is continuous, and $H(u) = \int_u^{u+1} H$ for all $u$. If $H \ne 0$, say $\sup H = M > 0$ (otherwise replace $\sigma$ by $-\sigma$), the supremum is attained at some $u_0$ because $H \to 0$ at $\pm\infty$; then $M = \int_{u_0}^{u_0 + 1} H \le M$ forces $H = M$ on $[u_0, u_0 + 1]$, and repeating at $u_0 + 1, u_0 + 2, \dots$ contradicts $H(s) \to 0$ as $s \to \infty$. So $H = 0$ and $\sigma = 0$, which is excluded.

A left-continuous function that vanishes almost everywhere vanishes everywhere, so $F$ is nonzero on a set of positive measure; with $\int F = 0$, $F(u) > 0$ for some $u$. Then $\sigma^+$ charges $[u, u + 1]$; let $a$ be the least point of the support of $\sigma^+|_{[u, u+1]}$, so $a \in \operatorname{spt}(\sigma^+)$ and $\sigma^+([u, a[) = 0$. Since $g_{u,u+1} - g_{a,u+1} = (u + 1 - x) 1_{[u, a[}$,

$$\int g_{a, u+1}\,d\sigma = F(u) + \int_{[u, a[} (u + 1 - x)\,d\sigma^-(x) \ge F(u) > 0,$$

which also forces $a < u + 1$. Take $b = u + 1$.


## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 5, the functions (13) and Lemma 5.2 with its proof.
