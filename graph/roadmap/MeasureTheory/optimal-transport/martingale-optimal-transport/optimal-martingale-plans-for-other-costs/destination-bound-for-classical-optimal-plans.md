# A bound on the number of destinations in classical optimal transport

Beiglböck and Juillet state the following result for the classical transport problem, without the martingale constraint, in §7.2, Theorem 7.2, p. 40 of arXiv:1208.1509v2 (not read; unverified).

Let $\mu$ and $\nu$ be Borel probability measures on $\mathbb R$ with finite first
moments. Let $k \ge 1$ be an integer and let $h : \mathbb R \to \mathbb R$ be twice
continuously differentiable. For each $b \in \mathbb R$, suppose that there are
at most $k$ distinct real numbers $z$ with $h'(z)=b$.

Take $c(x,y)=h(y-x)$ and assume $c(x,y) \ge f(x)+g(y)$ for all $x,y$, with
$f$ integrable under $\mu$ and $g$ integrable under $\nu$. Suppose that the
classical transport value is finite:

$$
C(\mu,\nu) = \inf_{\gamma \in \Pi(\mu,\nu)} \int c\,d\gamma < +\infty,
$$

where $\Pi(\mu,\nu)$ consists of all couplings of $\mu$ and $\nu$, with no
martingale constraint.

Let $\pi$ be any coupling attaining this infimum. It admits a disintegration
$(\pi_x)_{x\in\mathbb R}$ over the first coordinate such that, for every real $x$,

$$
\mu(\{x\})>0 \quad\text{or}\quad |\operatorname{supp}(\pi_x)|\le k.
$$

Here $\pi_x$ is a regular conditional law of the second coordinate given that
the first is $x$. Its support consists of the points all of whose open
neighborhoods have positive $\pi_x$-measure. If $\mu$ has no point masses, the
support bound holds for $\mu$-almost every $x$ for any disintegration of $\pi$.

## Depends on

- [Couplings](../../monge-kantorovich-existence-theorem/couplings.md)
- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md) (the integrable lower bound only)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Cyclical monotonicity of finite-cost optimal couplings](cyclical-monotonicity-of-finite-cost-optimizers.md)
- [Two-sided accumulation of fibers of uncountably many sizes](../left-curtain-martingale-coupling/two-sided-accumulation-of-fibers.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Existence of regular conditional distributions (kernel form)](../../../../Probability/foundations/regular-conditional-distributions/exists-regular-conditional-distribution.md)

## Sources

- M. Beiglböck and N. Juillet, [*On a problem of optimal transport under marginal martingale constraints*](https://arxiv.org/pdf/1208.1509v2), The Annals of Probability 44 (2016), 42–106, §1.1, problem (1), pp. 1–2, and §7.2, Theorem 7.2, p. 40 of the arXiv:1208.1509v2 reprint (not read; unverified).
