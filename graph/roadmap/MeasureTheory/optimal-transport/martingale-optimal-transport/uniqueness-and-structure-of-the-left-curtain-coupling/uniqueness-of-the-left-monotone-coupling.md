# Uniqueness of the left-monotone martingale coupling

Let $\pi$ be a [left-monotone](../left-curtain-martingale-coupling/left-monotone-martingale-transport-plan.md) martingale transport plan between probability measures with finite first moment, with marginals $\mu$ and $\nu$. Then $\pi$ is the [left-curtain transport plan](../left-curtain-martingale-coupling/left-curtain-transport-plan.md) $\pi_{lc}$ from $\mu$ to $\nu$. Consequently, for probability measures $\mu \preceq_C \nu$ with finite first moment there is exactly one left-monotone martingale transport plan from $\mu$ to $\nu$, namely $\pi_{lc}$.

## Depends on

- [Left-monotone martingale transport plans](../left-curtain-martingale-coupling/left-monotone-martingale-transport-plan.md)
- [The left-curtain transport plan](../left-curtain-martingale-coupling/left-curtain-transport-plan.md)

## Proof depends on

- [The left-curtain transport plan is left-monotone](../left-curtain-martingale-coupling/left-curtain-transport-plan-is-left-monotone.md)
- [The shadow of a measure](../left-curtain-martingale-coupling/the-shadow-of-a-measure.md)
- [Associativity of the shadow](../left-curtain-martingale-coupling/associativity-of-the-shadow.md)
- [Right ends of supports in the convex order](right-ends-of-supports-in-the-convex-order.md)
- [A positive tent integral for signed measures of mass zero](positive-tent-integral-for-signed-measures.md)
- [Jensen's inequality](../../../integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Proof

For a martingale plan $\rho$ from $\mu$ let $\nu^\rho_x$ be the second marginal of $\rho$ restricted to $]-\infty, x] \times \mathbb R$. By Jensen's inequality for the conditional laws, $\mu|_I \preceq_C$ the second marginal of $\rho$ restricted to $I \times \mathbb R$, for every interval $I$. The left-curtain plan is characterized by $\nu^{\pi_{lc}}_x = S^\nu(\mu|_{]-\infty, x]})$ for all $x$, so if $\nu^\pi_x = \nu^{\pi_{lc}}_x$ for every $x$, then $\pi = \pi_{lc}$ by the uniqueness in its definition. Suppose instead $\sigma_x = \nu^{\pi_{lc}}_x - \nu^\pi_x \ne 0$ for some $x$; it has mass $0$, and $\nu^{\pi_{lc}}_x \preceq_C \nu^\pi_x$ by minimality of the shadow. The tent lemma gives $u \in \operatorname{spt}(\sigma_x^+)$ and $v > u$ with $\int g_{u,v}\,d\sigma_x > 0$.

Let $\Gamma$ be a monotonicity set of $\pi$; then $\pi_t$ is concentrated on $\Gamma_t = \{y : (t, y) \in \Gamma\}$ for $\mu$-almost every $t$. Since $\sigma_x^+ \le \nu - \nu^\pi_x$, the second marginal of $\pi$ on $]x, \infty[ \times \mathbb R$ charges every neighbourhood of $u$, so there are $(x'_n, u_n) \in \Gamma$ with $x'_n > x$ and $u_n \to u$. For $t \le x$, monotonicity forbids points of $\Gamma_t$ on both sides of $u_n$, and hence

$$\Gamma_t \cap\, ]-\infty, u[\, = \emptyset \quad \text{or} \quad \Gamma_t \cap\, ]u, \infty[\, = \emptyset \qquad (t \le x). \tag{$*$}$$

As $\pi_t$ has barycenter $t$, $(*)$ shows that for almost every $t \le \min(x, u)$, $\pi_t$ is concentrated on $]-\infty, u]$, and for almost every $t \in\, ]u, x]$ on $[u, \infty[$. On $]-\infty, u]$ the function $g_{u,v}$ equals $(v - u) 1_{\{u\}}$.

*Case $x \le u$.* Then $\nu^\pi_x$ is concentrated on $]-\infty, u]$. By the support lemma applied to $\nu^{\pi_{lc}}_x \preceq_C \nu^\pi_x$, $\nu^{\pi_{lc}}_x$ is also concentrated on $]-\infty, u]$, with $\nu^{\pi_{lc}}_x(\{u\}) \le \nu^\pi_x(\{u\})$. So $\int g_{u,v}\,d\nu^{\pi_{lc}}_x \le \int g_{u,v}\,d\nu^\pi_x$, contradicting $\int g_{u,v}\,d\sigma_x > 0$.

*Case $u < x$.* As in the first case, $\nu^{\pi_{lc}}_u \preceq_C \nu^\pi_u$, both are concentrated on $]-\infty, u]$, and $\nu^{\pi_{lc}}_u(\{u\}) \le \nu^\pi_u(\{u\})$, so $\int g_{u,v}\,d\nu^{\pi_{lc}}_u \le \int g_{u,v}\,d\nu^\pi_u$. The measure $\eta = \nu^\pi_x - \nu^\pi_u$ is concentrated on $[u, \infty[$ and $\mu|_{]u, x]} \preceq_C \eta$; and $\eta \le (\nu - \nu^\pi_u)|_{[u, \infty[} \le \nu - \nu^{\pi_{lc}}_u$, because both $\nu^\pi_u$ and $\nu^{\pi_{lc}}_u$ vanish on $]u, \infty[$ and the atom of $\nu^{\pi_{lc}}_u$ at $u$ is the smaller. By associativity,

$$\nu^{\pi_{lc}}_x - \nu^{\pi_{lc}}_u = S^{\nu - \nu^{\pi_{lc}}_u}(\mu|_{]u, x]}) \preceq_C \eta.$$

The convex function $\varphi(y) = (v - y)^+$ satisfies $\varphi \ge g_{u,v}$ with equality on $[u, \infty[$, so

$$\int g_{u,v}\,d(\nu^{\pi_{lc}}_x - \nu^{\pi_{lc}}_u) \le \int \varphi\,d(\nu^{\pi_{lc}}_x - \nu^{\pi_{lc}}_u) \le \int \varphi\,d\eta = \int g_{u,v}\,d\eta .$$

Adding the two inequalities gives $\int g_{u,v}\,d\nu^{\pi_{lc}}_x \le \int g_{u,v}\,d\nu^\pi_x$, the same contradiction.

The last sentence of the statement combines this with the existence of $\pi_{lc}$ and its left-monotonicity.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 5, Theorem 5.3 and its proof, Remark 5.4, and Theorem 1.5 (stated in Section 1.3).
