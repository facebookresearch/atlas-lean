# A constructive variational lemma for continuous costs

Let $\mu \preceq_C \nu$ be probability measures with finite first moment, $c$ a continuous cost satisfying the sufficient integrability condition, and $\pi$ an optimal martingale transport plan of finite cost, with a disintegration $(\pi_x)$ and a set $S$ of regular points as in the lemma on [regular points of a disintegration](regular-points-of-a-disintegration.md). Let $\Gamma = \{(x, y) : x \in S,\ y \in \operatorname{spt}(\pi_x)\}$. Then every martingale transport plan $\alpha$ with finite support contained in $\Gamma$ is optimal between its marginals, and every finitely supported [variation](variations-of-martingale-transport-plans.md) $\sigma$ with $\operatorname{spt}(\sigma^+) \subseteq \Gamma$ satisfies $\int c\,d\sigma \le 0$. In particular $\pi(\Gamma) = 1$, and $\Gamma$ has the property of the [variational lemma](../left-curtain-martingale-coupling/variational-lemma-for-martingale-optimal-transport.md).

## Depends on

- [Regular points of a disintegration](regular-points-of-a-disintegration.md)
- [Variations of martingale transport plans](variations-of-martingale-transport-plans.md)
- [The variational lemma for martingale optimal transport](../left-curtain-martingale-coupling/variational-lemma-for-martingale-optimal-transport.md)

## Proof depends on

- [Points of a regular fiber are seen by nearby fibers](points-of-a-regular-fiber-are-seen-by-nearby-fibers.md)
- [Positive variations near a finitely supported positive variation](positive-variations-near-a-finitely-supported-variation.md)
- [Spreading a positive variation over nearby fibers](spreading-a-positive-variation-over-nearby-fibers.md)
- [Averaging spread variations below the plan](averaging-spread-variations-below-the-plan.md)
- [Optimality through variations](optimality-through-variations.md)

## Proof route

Given a positive finitely supported variation $\sigma$ with $\sigma^+$ in $\Gamma$, the proof spreads it over nearby regular fibers into variations $\sigma_{t_1, \dots, t_n}$ that stay positive, averages them over sets $A_i$ of positive measure, and obtains a positive variation $\tilde\sigma$ with $\tilde\sigma^+ \le \pi$, so that $\pi - \tilde\sigma$ is cheaper than $\pi$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.2, Theorem B.4 and its proof.
