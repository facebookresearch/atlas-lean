# Strong solutions of multidimensional SDEs with bounded Lipschitz time-dependent coefficients

Let $d \ge 1$, let $(\Omega, \mathcal F, (\mathcal F_t)_{t \ge 0}, \mathbb P)$ be a filtered probability space, and let $\beta = (\beta^1, \ldots, \beta^d)$ be a $d$-dimensional $(\mathcal F_t)$-[Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md). Let $\sigma : [0, \infty) \times \mathbb R^d \to \mathbb R^{d \times d}$ and $b : [0, \infty) \times \mathbb R^d \to \mathbb R^d$ be Borel measurable, and suppose there are constants $A, C \ge 0$ such that for all $t \ge 0$ and $x, y \in \mathbb R^d$

$$
\|\sigma(t, x) - \sigma(t, y)\| \le A\,|x - y|, \qquad |b(t, x) - b(t, y)| \le A\,|x - y|, \qquad \|\sigma(t, x)\| \le C, \qquad |b(t, x)| \le C .
$$

Let $s_0 \ge 0$ and let $\xi_0$ be an $\mathcal F_{s_0}$-measurable random vector in $\mathbb R^d$ with $\mathbb E|\xi_0|^2 < \infty$. Then there is a progressively measurable process $(\xi_t)_{t \ge s_0}$ with almost surely continuous paths such that, for every $t \ge s_0$, almost surely

$$
\xi_t = \xi_0 + \int_{s_0}^t \sigma(r, \xi_r)\, d\beta_r + \int_{s_0}^t b(r, \xi_r)\, dr ,
$$

where the $i$-th coordinate of $\int_{s_0}^t \sigma(r, \xi_r)\, d\beta_r$ is $\sum_{j=1}^d \int_{s_0}^t \sigma_{ij}(r, \xi_r)\, d\beta^j_r$, each term an [Itô integral](../it-integral/ito-integral-2.md). The solution is unique: any other progressively measurable process with almost surely continuous paths satisfying the same equation is indistinguishable from $\xi$.

## Depends on

- [Multidimensional Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Itô integral process](../it-integral/ito-integral-2.md)

## Proof depends on

- [Itô isometry for progressive integrands](../it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Doob's $L^2$ maximal inequality for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/doob-l2-maximal-inequality-right-continuous.md)
- [Continuous modification of the Itô integral](../it-integral/ito-integral-continuous-modification.md)

## Expansion

A proof page must establish, following Picard's method for ordinary differential equations:

- The iterates $\xi^0_t = \xi_0$ and $\xi^{k}_t = \xi_0 + \int_{s_0}^t \sigma(r, \xi^{k-1}_r)\, d\beta_r + \int_{s_0}^t b(r, \xi^{k-1}_r)\, dr$ are well defined, progressively measurable and continuous, by induction.
- On a fixed interval $[s_0, T]$, the differences $\eta^k = \xi^k - \xi^{k-1}$ satisfy $\mathbb E \sup_{s_0 \le u \le t} |\eta^{k+1}_u|^2 \le K \int_{s_0}^t \mathbb E \sup_{s_0 \le v \le r} |\eta^k_v|^2\, dr$, with $K$ depending only on $A$ and $T$, by the Lipschitz bounds, Doob's inequality and the Itô isometry; iterating gives a bound $K^k (t - s_0)^k / k!$ times a constant, so the iterates converge almost surely, uniformly on $[s_0, T]$, to a continuous solution.
- Uniqueness by the same estimate applied to the difference of two solutions, with a Gronwall argument.

## Related topics

- [Strong solutions of SDEs with Lipschitz coefficients](../sde-lipschitz-exists-unique.md) states the one-dimensional, time-homogeneous case.
- [Global strong solutions of multidimensional Itô SDEs under local monotonicity and coercivity](multidimensional-ito-sde-global-strong-solution-local-monotonicity.md) includes the time-independent case of this page, started at time $0$ on a filtration satisfying the usual conditions.

## Sources

- S. R. S. Varadhan, *Stochastic Processes*, lecture notes, Courant Institute of Mathematical Sciences, New York University, Fall 2000, <https://math.nyu.edu/~varadhan/processes.html>, Chapter 4 (<https://math.nyu.edu/~varadhan/processes/chapter4.pdf>), Section 4.1: assumptions H1 to H3 (p. 47) and Theorem 4.1 with its proof (pp. 48 to 50).
