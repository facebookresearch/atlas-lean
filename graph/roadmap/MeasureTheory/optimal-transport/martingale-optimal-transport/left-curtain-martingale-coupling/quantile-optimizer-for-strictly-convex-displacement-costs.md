# The quantile optimizer for strictly convex displacement costs

Beiglböck and Juillet (2016, §1.2, Corollary 1.2) (not read; unverified) state the following.

Let $\mu,\nu$ be Borel probability measures on $\mathbb R$ and let $h:\mathbb R\to\mathbb R$ be strictly convex. Suppose $c(x,y)=h(y-x)\ge a(x)+b(y)$ for all $x,y$, for real Borel functions $a\in L^1(\mu)$ and $b\in L^1(\nu)$. Let

$$
C=\inf_{\gamma\in\Pi(\mu,\nu)}\int c\,d\gamma
$$

be finite, where $\Pi(\mu,\nu)$ consists of all couplings, without a martingale constraint.

There is exactly one coupling attaining $C$. It is the law $\pi_{\mathrm{HF}}$ of $(G_\mu(U),G_\nu(U))$ for one uniform random variable $U$ on $(0,1)$, where $G_\rho(u)=\inf\{x\in\mathbb R:\rho((-\infty,x])\ge u\}$ for $\rho=\mu,\nu$ and $0<u<1$.

## Depends on

- [Couplings](../../monge-kantorovich-existence-theorem/couplings.md)
- [The martingale optimal transport problem and competitors](martingale-optimal-transport-problem-and-competitors.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Joint distribution of the quantile coupling](joint-distribution-of-the-quantile-coupling.md)

## Proof depends on

- [Order criterion for strictly convex displacement costs](order-criterion-for-strictly-convex-displacement-costs.md)
- [Monotonicity of the quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-mono-on.md)

## Sources

- M. Beiglböck and N. Juillet, [*On a problem of optimal transport under marginal martingale constraints*](https://doi.org/10.1214/14-AOP966), Annals of Probability 44 (2016), 42–106, §1.1, (1), and §1.2, Corollary 1.2 and the quantile formula following it (not read; unverified).
- For the joint distribution formula only: C. Boubel and N. Juillet, [*The Markov-quantile process attached to a family of marginals*](https://jep.centre-mersenne.org/item/10.5802/jep.177.pdf#page=27), Journal de l’École polytechnique, Mathématiques 9 (2022), §3.2, pp. 26–28, (11), Proposition/Definition 3.18, Definition 3.23 and Remark 3.24.
