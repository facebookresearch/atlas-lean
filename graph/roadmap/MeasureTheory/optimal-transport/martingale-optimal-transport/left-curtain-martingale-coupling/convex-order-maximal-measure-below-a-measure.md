# A convex-order maximal measure below a given measure

In the notation of the page on [convex order for finite measures](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md), let $\mu \preceq_E \nu$ and let $F^\nu_\mu$ be the set of measures $\eta$ with $\mu \preceq_C \eta$ and $\eta \le \nu$. Then $F^\nu_\mu$ has a greatest element for $\preceq_C$: there is $T^\nu(\mu) \in F^\nu_\mu$ with $\eta \preceq_C T^\nu(\mu)$ for every $\eta \in F^\nu_\mu$.

## Depends on

- [Convex order and martingale transport plans for finite measures](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md)

## Proof depends on

- [The extended convex order through a dominated measure](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/extended-convex-order-through-a-dominated-measure.md)
- [Elementary relations in the convex order](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/elementary-relations-in-the-convex-order.md)

## Proof

Let $k$ be the mass of $\mu$; for $k = 0$ the set $F^\nu_\mu$ is $\{0\}$. By the construction in the proof of [the dominated-measure proposition](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/extended-convex-order-through-a-dominated-measure.md), there are $\theta \in F^\nu_\mu$ and $-\infty \le p \le q \le \infty$ such that $\theta$ is concentrated outside $]p, q[$ and $\nu - \theta$ is concentrated on $[p, q] \cap \mathbb R$; put $T^\nu(\mu) = \theta$. Let $\eta \in F^\nu_\mu$. Outside $[p, q]$, $\eta \le \nu = \theta$, so $\eta - (\eta \wedge \theta)$ is concentrated on $[p, q] \cap \mathbb R$, while $\theta - (\eta \wedge \theta)$ is concentrated outside $]p, q[$. Both $\eta$ and $\theta$ have the mass and barycenter of $\mu$, so the two reduced measures have equal mass and equal first moment.

- If $p < q$ are finite, part 6 of the [elementary relations](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/elementary-relations-in-the-convex-order.md) gives $\eta \preceq_C \theta$.
- If $p = q$, the first reduced measure is a multiple of the Dirac mass at $p$ with the barycenter of the second, so by parts 3 and 4 of the elementary relations $\eta \preceq_C \theta$.
- If $p = -\infty$ (or $q = +\infty$), the reduced measures lie on opposite sides of the finite endpoint and have the same barycenter, so both are the same multiple of the Dirac mass there, and $\eta = \theta$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.2, Lemma 4.5 and its proof.
