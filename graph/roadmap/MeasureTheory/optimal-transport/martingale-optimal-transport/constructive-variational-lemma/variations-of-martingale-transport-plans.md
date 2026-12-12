# Variations of martingale transport plans

A *variation* is a finite signed Borel measure $\sigma$ on $\mathbb R^2$, with Jordan decomposition $\sigma = \sigma^+ - \sigma^-$, such that:

1. both marginals of $\sigma$ vanish (in particular $\sigma(\mathbb R^2) = 0$);
2. the second marginal of $|\sigma| = \sigma^+ + \sigma^-$ has finite first moment;
3. for a disintegration $(\sigma_x)$ of $\sigma$ with respect to the first marginal of $|\sigma|$, the positive and negative parts of $\sigma_x$ have the same mean for almost every $x$.

The set of variations is $V$. For a cost $c$, a variation is *positive* if $\int c\,d\sigma > 0$ and *negative* if $\int c\,d\sigma < 0$. For a measure $\alpha \ge 0$ on $\mathbb R^2$ whose second marginal has finite first moment, $\beta$ is a [competitor](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md) of $\alpha$ exactly when $\alpha - \beta \in V$ and $\beta \ge 0$.

## Depends on

- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.2, the set $V$ of variations and the remarks after its definition.
