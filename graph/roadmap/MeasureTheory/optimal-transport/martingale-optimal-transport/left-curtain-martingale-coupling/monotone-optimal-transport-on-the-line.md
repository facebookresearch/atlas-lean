# Monotone optimal transport on the line for strictly convex costs

Let $\mu, \nu$ be probability measures on $\mathbb R$ and $c(x, y) = h(y - x)$ with $h$ strictly convex, satisfying the sufficient integrability condition of the [martingale optimal transport problem](martingale-optimal-transport-problem-and-competitors.md), and let the classical transport value $C(\mu, \nu) = \inf_\pi \int c\,d\pi$ over all couplings be finite.

1. A coupling $\pi$ is optimal if and only if it is concentrated on a set $\Gamma$ such that $(x, y), (x', y') \in \Gamma$ and $x < x'$ imply $y \le y'$.
2. The unique optimal coupling is the quantile (Hoeffding–Fréchet) coupling $\pi_{HF} = (G_\mu \otimes G_\nu)_\# \lambda|_{[0, 1]}$.
3. If $\mu$ has no atoms, $\pi_{HF}$ is concentrated on the graph of the increasing map $T = G_\nu \circ F_\mu$, and $T_\# \mu = \nu$.

## Depends on

- [Couplings](../../monge-kantorovich-existence-theorem/couplings.md)
- [The martingale optimal transport problem and competitors](martingale-optimal-transport-problem-and-competitors.md)

## Proof depends on

- [Couplings](../../monge-kantorovich-existence-theorem/couplings.md)

## Expansion

These are classical facts; see Jakubowski's lecture notes and Villani's books. A proof needs pages for cyclical monotonicity of optimal plans and for the quantile coupling, linked here, or direct one-dimensional proofs. Until these are in place, this page is not ready.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 1.2, Theorem 1.1 and Corollaries 1.2 and 1.3.
