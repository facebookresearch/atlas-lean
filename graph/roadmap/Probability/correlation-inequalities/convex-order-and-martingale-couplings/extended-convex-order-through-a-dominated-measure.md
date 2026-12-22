# The extended convex order through a dominated measure

For $\mu, \nu$ in the set $\mathcal M$ of the page on [convex order for finite measures](convex-order-of-finite-measures.md):

1. $\mu \preceq_E \nu$ if and only if there is a measure $\theta \le \nu$ with $\mu \preceq_C \theta$;
2. if $\mu$ and $\nu$ have the same mass, $\mu \preceq_E \nu$ if and only if $\mu \preceq_C \nu$.

## Depends on

- [Convex order and martingale transport plans for finite measures](convex-order-of-finite-measures.md)

## Proof depends on

- [Elementary relations in the convex order](elementary-relations-in-the-convex-order.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Proof

*Part 2.* $\preceq_C$ implies $\preceq_E$ by definition. Conversely let $\mu \preceq_E \nu$ with equal masses and $\varphi$ convex. If $\int \varphi^+\,d\nu = \infty$ there is nothing to prove. Otherwise, for $y < 0$ the function $\varphi \vee y$ is convex and $\varphi \vee y - y \ge 0$, so $\int \varphi \vee y\,d\mu \le \int \varphi \vee y\,d\nu$ because the masses agree. As $y \to -\infty$, $\varphi \vee y \downarrow \varphi$, dominated above by $\varphi^+$, which is integrable for $\nu$ and, since $\int \varphi^+\,d\mu \le \int \varphi^+\,d\nu$, for $\mu$; and $\varphi \vee y \ge \varphi \ge \ell$ for an affine $\ell$. Dominated convergence, applied to $\varphi \vee y - \ell \ge 0$, gives $\int \varphi\,d\mu \le \int \varphi\,d\nu$.

*Part 1, "if".* For nonnegative convex $\varphi$, $\int \varphi\,d\mu \le \int \varphi\,d\theta \le \int \varphi\,d\nu$.

*Part 1, "only if".* Let $\mu \preceq_E \nu$; taking $\varphi \equiv 1$ shows $k = \mu(\mathbb R) \le \nu(\mathbb R)$, and after scaling we may assume $\nu(\mathbb R) = 1$; if $k = 0$ take $\theta = 0$, so let $k > 0$ and $m$ be the barycenter of $\mu$. Let $G$ be the quantile function of $\nu$ and, for $\zeta \in [0, k]$, let $\theta_\zeta$ be the image under $G$ of Lebesgue measure on $[0, 1] \setminus [\zeta, \zeta + 1 - k]$, a measure of mass $k$ below $\nu$ whose barycenter depends continuously on $\zeta$. The nonnegative convex functions $(u - G(1 - k))^+$ and $(G(k) - u)^+$ give, as in the splitting lemma for atoms, that the barycenter of $\theta_0$ is at least $m$ and that of $\theta_k$ at most $m$; by the intermediate value theorem some $\theta = \theta_\zeta$ has barycenter $m$. If $k = 1$, $\theta = \nu$ and part 2 applies; let $k < 1$. Suppose first $0 < \zeta < k$, so that $p = G(\zeta) \le q = G(\zeta + 1 - k)$ are finite. For convex $\varphi$, subtract an affine function (which does not change the comparison, since $\mu$ and $\theta$ have the same mass and barycenter) so that $\varphi$ vanishes at $p = G(\zeta)$ and $q = G(\zeta + 1 - k)$, or, if $p = q$, so that $\varphi \ge 0$ with $\varphi(p) = 0$. Then $\varphi \le 0$ on $[p, q]$ and $\varphi \ge 0$ outside, $\theta$ is concentrated outside $]p, q[$, and $\nu - \theta$ is concentrated on $[p, q]$, so

$$\int \varphi\,d\mu \le \int \varphi^+\,d\mu \le \int \varphi^+\,d\nu = \int \varphi^+\,d\theta = \int \varphi\,d\theta .$$

If $\zeta = 0$, the inequalities that located the barycenter of $\theta_0$ become equalities, so $\int (u - q)^-\,d\mu(u) = 0$ with $q = G(1 - k)$: $\mu$ and $\theta$ are concentrated on $[q, \infty[$ and $\nu - \theta$ on $]-\infty, q]$. With $\ell$ the tangent of $\varphi$ at $q$ of slope $\varphi'_+(q)$, the function equal to $\varphi - \ell$ on $[q, \infty[$ and to $0$ elsewhere is nonnegative and convex, so the same chain gives $\int (\varphi - \ell)\,d\mu \le \int (\varphi - \ell)\,d\theta$. The case $\zeta = k$ is symmetric.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.1, Definition 4.3 with the discussion after it, Proposition 4.4 with its proof and the converse remark.
