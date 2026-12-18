# Classical optimal plans split mass in at most k points

Let $\mu, \nu$ be probability measures and $c(x, y) = h(y - x)$ with $h$ twice continuously differentiable, satisfying the sufficient integrability condition of the [martingale optimal transport problem](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md), and assume the classical transport value $C(\mu, \nu)$ is finite. If for every $b \in \mathbb R$ the equation $h'(z) = b$ has at most $k$ solutions, then every optimal coupling $\pi$ has a disintegration $(\pi_x)$ such that for every $x$, $\mu(\{x\}) > 0$ or $|\operatorname{spt}(\pi_x)| \le k$; if $\mu$ has no atoms, $|\operatorname{spt}(\pi_x)| \le k$ for $\mu$-almost every $x$ for every disintegration.

## Depends on

- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)
- [Couplings](../../monge-kantorovich-existence-theorem/couplings.md)

## Proof depends on

- [Two-sided accumulation of fibers of uncountably many sizes](../left-curtain-martingale-coupling/two-sided-accumulation-of-fibers.md)

## Expansion

This is the classical analogue of the martingale result, the version of the argument where horizontal instead of affine lines meet the graph of $h'$. A proof replaces the variational lemma by cyclical monotonicity of optimal couplings and the barycenter-preserving competitors by exchanges of two destinations. It needs a page for cyclical monotonicity of optimal couplings, and the argument written in full. Until these are in place, this page is not ready.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 7.2, Theorem 7.2.
