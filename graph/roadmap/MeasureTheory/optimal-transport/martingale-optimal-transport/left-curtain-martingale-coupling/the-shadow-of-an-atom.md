# The shadow of an atom

In the notation of the [shadow](the-shadow-of-a-measure.md), let $\delta = \alpha \delta_x$ be an atom with $\delta \preceq_E \nu$, and let $G_\nu$ be the quantile function of $\nu$. Then $S^\nu(\delta)$ is the restriction of $\nu$ between two quantiles, $S^\nu(\delta) = (G_\nu)_\# \lambda|_{[s, s + \alpha]}$, for the $s$ at which this measure has barycenter $x$.

## Depends on

- [The shadow of a measure](the-shadow-of-a-measure.md)

## Proof depends on

- [Splitting off an atom in the convex order](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/splitting-off-an-atom-in-the-convex-order.md)
- [Elementary relations in the convex order](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/elementary-relations-in-the-convex-order.md)
- [The extended convex order through a dominated measure](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/extended-convex-order-through-a-dominated-measure.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [The shadow of a measure](the-shadow-of-a-measure.md)

## Proof

Let $G = G_\nu$, let $t = \nu(\mathbb R) - \alpha$, and for $s \in [0, t]$ let $\nu_s = G_\# \lambda|_{[s, s + \alpha]}$ with barycenter $B(s)$, continuous in $s$. By [the dominated-measure proposition](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/extended-convex-order-through-a-dominated-measure.md) there is $\theta \le \nu$ with $\delta \preceq_C \theta$, so $\theta$ has mass $\alpha$ and barycenter $x$. Since $\theta \le \nu$, $\nu(]-\infty, y]) - t \le \theta(]-\infty, y]) \le \nu(]-\infty, y])$ for all $y$, so $G(r) \le G_\theta(r) \le G(r + t)$ for $r \in\, ]0, \alpha]$, and integrating gives $B(0) \le x \le B(t)$. By the intermediate value theorem some $\nu' = \nu_s$ has barycenter $x$; it satisfies $\nu' \le \nu$ and, by the atom criterion of the [elementary relations](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/elementary-relations-in-the-convex-order.md), $\delta \preceq_C \nu'$.

Let $\eta$ satisfy $\delta \preceq_C \eta \le \nu$, so $\eta$ has mass $\alpha$ and barycenter $x$. Put $a = G(s)$ and $b = G(s + \alpha)$. If $a = b$, then $\nu' = \alpha \delta_a$ and $a = x$, so $\nu' \preceq_C \eta$ by the atom criterion. If $a < b$, then $\nu' = \nu$ on $]a, b[$, so $\eta \le \nu'$ there: $\eta - (\eta \wedge \nu')$ is concentrated outside $]a, b[$ and $\nu' - (\eta \wedge \nu')$ on $[a, b]$, and part 6 of the elementary relations gives $\nu' \preceq_C \eta$. So $\nu'$ satisfies the three properties of [the shadow](the-shadow-of-a-measure.md), and by its uniqueness $\nu' = S^\nu(\delta)$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.2, Example 4.7.
