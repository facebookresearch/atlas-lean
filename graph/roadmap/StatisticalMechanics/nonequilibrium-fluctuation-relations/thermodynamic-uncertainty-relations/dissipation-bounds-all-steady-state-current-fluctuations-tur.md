# Dissipation bounds all steady-state current fluctuations

Let $X$ be an ergodic continuous-time Markov jump process on a finite state space with rates $r(y, z)$ such that $r(z, y) > 0$ whenever $r(y, z) > 0$, with stationary law $\pi$. On each edge $\{y, z\}$ with positive rates write $j^\pi(y, z) = \pi(y) r(y,z) - \pi(z) r(z,y)$ for the mean current, $F(y, z) = \ln\frac{\pi(y) r(y,z)}{\pi(z) r(z,y)}$ for the force and $\sigma^\pi(y, z) = j^\pi(y, z) F(y, z) \ge 0$ for the entropy production rate (local detailed balance identifies $F$ with a thermodynamic force). The empirical currents $J_T(y,z)/T$ satisfy a large deviation principle with rate function $I$, and $I(j) = \infty$ unless $j$ is conservative, $\sum_z j(y, z) = 0$ at every state $y$.

For a generalized current $J_d = \sum_{y<z} d(y,z) J_T(y,z)$ with nonzero mean rate $j_d^\pi$ and total entropy production rate $\Sigma^\pi = \sum_{y<z} \sigma^\pi(y,z)$, and with the scaled variance $V_d = \lim_{T\to\infty} \mathrm{Var}(J_d(T))/T$, Gingrich, Horowitz, Perunov and England (2016) state the thermodynamic uncertainty relation $V_d\, \Sigma^\pi \ge 2 (j_d^\pi)^2$ (Eq. (8); units $k_B = 1$). The bounds on the rate function that they derive it from (Eqs. (3)–(5)) and the curvature form of the relation, $I''(j_d^\pi) \le \Sigma^\pi / (2 (j_d^\pi)^2)$, are stated on the pages of [Thermodynamic uncertainty relation, curvature form](current-fluctuation-bound/README.md), under a setting that requires a nonzero stationary current on every edge of positive rate, and the curvature form under further differentiability hypotheses.

## Depends on

- [Large deviation principle for a sequence of measures](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md)
- [Rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Joint large deviations of the empirical measure and current of a Markov chain](joint-large-deviations-of-empirical-measure-and-current.md)

## Proof depends on

- [Joint large deviations of the empirical measure and current of a Markov chain](joint-large-deviations-of-empirical-measure-and-current.md): the current-only principle, by contraction
- [Thermodynamic uncertainty relation, curvature form](current-fluctuation-bound/uncertainty-relation.md): the bound on $I''(j_d^\pi)$

## Expansion

1. The large deviation principle for the empirical currents alone, obtained by contraction from the [joint principle for the empirical measure and current](joint-large-deviations-of-empirical-measure-and-current.md) for finite chains, and the identification of its rate function with the contracted rate function $I(j) = \inf_p I(p, j)$ of [Current Rate](current-fluctuation-bound/current-rate.md).
2. The identification of the scaled variance $V_d$ with $1 / I''(j_d^\pi)$ for the rate function of the generalized current, from a source that proves it (the source above asserts it on p. 2 of arXiv:1512.02212v3: "the current's variance is obtained from the rate function as $I''(j_d^\pi) = 1/\mathrm{Var}(j_d)$"). Under the hypotheses of the [curvature form](current-fluctuation-bound/uncertainty-relation.md) (a nonzero stationary current on every edge of positive rate, and its differentiability hypotheses), this gives the relation $V_d\, \Sigma^\pi \ge 2 (j_d^\pi)^2$; the unscaled variance of $J_d(T)/T$ tends to $0$ and does not satisfy the bound.
3. Chains with an edge of positive rate whose stationary current is zero, which the module's setting excludes: a settling source for the relation, or for the per-edge bound on the current rate function, without that hypothesis. Gingrich et al. state no convention for such edges; their Eq. (3) divides by $j^\pi(y, z)^2$.

## Sources

- T. R. Gingrich, J. M. Horowitz, N. Perunov and J. L. England, Dissipation bounds all steady-state current fluctuations, Phys. Rev. Lett. 116 (2016), 120601, Eqs. (3), (4) and (8). <https://arxiv.org/abs/1512.02212>
