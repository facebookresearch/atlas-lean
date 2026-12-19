# Map of the optimal plan from an atomless source

Beiglböck and Juillet (2016, §1.2, Corollary 1.3) (not read; unverified) state the following.

Let $\mu,\nu$ be Borel probability measures on $\mathbb R$ and let $h:\mathbb R\to\mathbb R$ be strictly convex. Suppose $c(x,y)=h(y-x)\ge a(x)+b(y)$ for all $x,y$, for real Borel functions $a\in L^1(\mu)$ and $b\in L^1(\nu)$. Let

$$
C=\inf_{\gamma\in\Pi(\mu,\nu)}\int c\,d\gamma
$$

be finite, where $\Pi(\mu,\nu)$ consists of all couplings, without a martingale constraint.

Assume also $\mu(\{x\})=0$ for every real $x$. Write $F_\mu(x)=\mu((-\infty,x])$ and $G_\rho(u)=\inf\{z\in\mathbb R:\rho((-\infty,z])\ge u\}$ for $\rho=\mu,\nu$ and $0<u<1$.

The optimal coupling $\pi_{\mathrm{HF}}$, the law of $(G_\mu(U),G_\nu(U))$ for $U$ uniform on $(0,1)$, is concentrated on the graph of the nondecreasing map

$$
T(x)=G_\nu(F_\mu(x))\qquad (0<F_\mu(x)<1).
$$

This domain has full $\mu$-measure and $T_\#\mu=\nu$, where $\#$ denotes pushforward. The map is specified only $\mu$-almost everywhere.

## Depends on

- [Couplings](../../monge-kantorovich-existence-theorem/couplings.md)
- [The martingale optimal transport problem and competitors](martingale-optimal-transport-problem-and-competitors.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Joint distribution of the quantile coupling](joint-distribution-of-the-quantile-coupling.md)
- [Monge's optimal transport problem and Kantorovich relaxation](../../geometric-and-dynamic-optimal-transport/monge-optimal-transport-problem.md)

## Proof depends on

- [The quantile optimizer for strictly convex displacement costs](quantile-optimizer-for-strictly-convex-displacement-costs.md)
- [The cdf is continuous exactly at the non-atoms](../../../../Probability/distributions/distribution-functions/cumulative-distribution-function/continuous-at-cdf-iff-measure-singleton.md)
- [Probability integral transform](../../../../Probability/distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)
- [Quantile inversion under a continuous cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/cdf-cdf-quantile-eq-of-continuous.md)
- [Monotonicity of the quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-mono-on.md)
- [Inverse transform sampling](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/inverse-transform-sampling/map-cdf-quantile-restrict-icc.md)

## Sources

- M. Beiglböck and N. Juillet, [*On a problem of optimal transport under marginal martingale constraints*](https://doi.org/10.1214/14-AOP966), Annals of Probability 44 (2016), 42–106, §1.1, (1), and §1.2, Corollary 1.3 and the almost-sure formula following it (not read; unverified).
