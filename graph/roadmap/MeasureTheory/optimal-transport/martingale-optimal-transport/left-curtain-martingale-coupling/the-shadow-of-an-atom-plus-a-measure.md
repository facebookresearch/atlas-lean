# The shadow of an atom plus a measure

In the notation of the [shadow](the-shadow-of-a-measure.md), let $\delta$ be an atom, $\gamma \in \mathcal M$ and $\delta + \gamma \preceq_E \nu$. Then $\gamma \preceq_E \nu - S^\nu(\delta)$ and

$$S^\nu(\delta + \gamma) = S^\nu(\delta) + S^{\nu - S^\nu(\delta)}(\gamma).$$

## Depends on

- [The shadow of a measure](the-shadow-of-a-measure.md)

## Proof depends on

- [Removing the shadow of an atom preserves domination](removing-the-shadow-of-an-atom-preserves-domination.md)
- [The shadow of an atom](the-shadow-of-an-atom.md)
- [Elementary relations in the convex order](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/elementary-relations-in-the-convex-order.md)
- [The shadow of a measure](the-shadow-of-a-measure.md)
- [Splitting off an atom in the convex order](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/splitting-off-an-atom-in-the-convex-order.md)
- [The extended convex order through a dominated measure](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/extended-convex-order-through-a-dominated-measure.md)

## Proof

*The extended order.* By [the shadow of an atom](the-shadow-of-an-atom.md), $S^\nu(\delta)$ is a quantile slice of $\nu$, so there is an open interval $I$ (possibly empty) with $S^\nu(\delta)$ concentrated on $\bar I$ and $\nu' = \nu - S^\nu(\delta)$ vanishing on $I$. Let $\varphi \ge 0$ be convex with linear growth, and let $\psi \ge \varphi$ be convex, equal to $\varphi$ outside $I$ and affine on $I$, as in the [splitting lemma](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/splitting-off-an-atom-in-the-convex-order.md) (if $I = \mathbb R$, then $\nu' = 0$ and $\gamma = 0$). Since $\psi \ge 0$ and $\delta + \gamma \preceq_E \nu$, $\int \psi\,d\delta + \int \psi\,d\gamma \le \int \psi\,d\nu$, and $\int \psi\,d\delta = \int \psi\,d S^\nu(\delta)$ because $\psi$ is affine on $\bar I$ and the two measures have the same mass and barycenter. So

$$\int \varphi\,d\gamma \le \int \psi\,d\gamma \le \int \psi\,d\nu' = \int \varphi\,d\nu'.$$

A general nonnegative convex $\varphi$ is the increasing limit of the nonnegative convex functions of linear growth $\max(\varphi_n, 0)$, with $\varphi_n$ the tangent truncations of part 2 of the [elementary relations](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/elementary-relations-in-the-convex-order.md), so monotone convergence gives $\gamma \preceq_E \nu'$.

*The identity.* Let $R = S^\nu(\delta) + S^{\nu'}(\gamma)$. Then $R \le S^\nu(\delta) + \nu' = \nu$ and, by additivity in the elementary relations, $\delta + \gamma \preceq_C R$. By [the shadow](the-shadow-of-a-measure.md) and its uniqueness, it suffices to show $R \preceq_C \eta$ for every $\eta$ with $\delta + \gamma \preceq_C \eta \le \nu$. For such $\eta$, $\delta \preceq_E \eta$, and the first part applied in $\eta$ gives $\gamma \preceq_E \eta - S^\eta(\delta)$; these two measures have the same mass, so $\gamma \preceq_C \eta - S^\eta(\delta)$ by the [dominated-measure proposition](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/extended-convex-order-through-a-dominated-measure.md), and the shadow of $\gamma$ in $\eta - S^\eta(\delta)$ is that whole measure. Hence $\eta = S^\eta(\delta) + S^{\eta - S^\eta(\delta)}(\gamma)$. Since $\eta \le \nu$, $S^\eta(\delta)$ is a candidate for the shadow of $\delta$ in $\nu$, so $S^\nu(\delta) \preceq_C S^\eta(\delta)$. By [the domination lemma](removing-the-shadow-of-an-atom-preserves-domination.md), $\eta - S^\eta(\delta) \le \nu'$, so likewise $S^{\nu'}(\gamma) \preceq_C S^{\eta - S^\eta(\delta)}(\gamma)$. Adding, $R \preceq_C \eta$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.3, Lemma 4.12 and its proof.
