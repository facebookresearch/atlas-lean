# Order criterion for strictly convex displacement costs

Beiglböck and Juillet, §1.2, Theorem 1.1 (not read; unverified), are cited for the following claim.

Let $\mu,\nu$ be Borel probability measures on $\mathbb R$ and let $h:\mathbb R\to\mathbb R$ be strictly convex. Suppose $c(x,y)=h(y-x)\ge a(x)+b(y)$ for all $x,y$, for real Borel functions $a\in L^1(\mu)$ and $b\in L^1(\nu)$. Let

$$
C=\inf_{\gamma\in\Pi(\mu,\nu)}\int c\,d\gamma
$$

be finite, where $\Pi(\mu,\nu)$ consists of all couplings, without a martingale constraint.

For $\pi\in\Pi(\mu,\nu)$ the equality $\int c\,d\pi=C$ holds if and only if there is a set $\Gamma\subseteq\mathbb R^2$ of full $\pi$-measure such that

$$
(x,y),(x',y')\in\Gamma,\quad x<x'\quad\Longrightarrow\quad y\le y'.
$$

## Depends on

- [Couplings](../../monge-kantorovich-existence-theorem/couplings.md)
- [The martingale optimal transport problem and competitors](martingale-optimal-transport-problem-and-competitors.md)

## Proof depends on

- [$c$-cyclical monotonicity of transport plan supports](../../geometric-and-dynamic-optimal-transport/c-cyclical-monotonicity.md)
- [Joint distribution of the quantile coupling](joint-distribution-of-the-quantile-coupling.md)
- [Tightness of transference plans](../../monge-kantorovich-existence-theorem/is-tight-measure-set-set-of-is-coupling.md)
- [The set of couplings is closed](../../monge-kantorovich-existence-theorem/is-closed-set-of-is-coupling.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Lower semicontinuity of the total cost](../../monge-kantorovich-existence-theorem/lower-semicontinuous-lintegral.md)

## Expansion

Separate attainment for a continuous signed cost with an integrable marginal lower bound from the two-point interchange inequality for strictly convex $h$, applied through cyclical monotonicity of finite-cost optimal couplings for nonnegative Borel costs (Beiglböck, Goldstern, Maresch and Schachermayer, 2009, Theorem 1(a)). Apply that theorem to $c(x,y)-a(x)-b(y)\ge0$: subtracting the integrable marginal lower bounds changes the total cost of every coupling by the same finite constant and preserves all permutation comparisons, since $\sum_i(a(x_i)+b(y_{\sigma(i)}))$ is the same for every permutation $\sigma$. Relate order on a full-measure set to the joint distribution of the quantile coupling.

## Sources

- M. Beiglböck and N. Juillet, [*On a problem of optimal transport under marginal martingale constraints*](https://doi.org/10.1214/14-AOP966), Annals of Probability 44 (2016), 42–106, §1.1, (1), and §1.2, Theorem 1.1 (not read; unverified).
