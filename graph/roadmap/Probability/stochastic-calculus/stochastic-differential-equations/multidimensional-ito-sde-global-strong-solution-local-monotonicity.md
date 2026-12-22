# Global strong solutions of multidimensional Itô SDEs under local monotonicity and coercivity

Let $(\Omega,\mathcal{F},(\mathcal{F}_t)_{t\geq 0},\mathbb{P})$ be a complete filtered probability space with the usual conditions, let $W$ be an $m$-dimensional Brownian motion relative to this filtration, and let $\xi$ be an $\mathcal{F}_0$-measurable $\mathbb{R}^d$-valued random variable with $\mathbb{E}|\xi|^2<\infty$. Let $b:\mathbb{R}^d\to\mathbb{R}^d$ and $\sigma:\mathbb{R}^d\to\mathbb{R}^{d\times m}$ be continuous. Suppose that:

1. for every $R>0$ there is $K_R\geq 0$ such that, whenever $|x|,|y|\leq R$,

    $$
    2\langle x-y,b(x)-b(y)\rangle+\|\sigma(x)-\sigma(y)\|_{\mathrm F}^2
    \leq K_R|x-y|^2;
    $$

2. there is $K\geq 0$ such that, for every $x\in\mathbb{R}^d$,

    $$
    2\langle x,b(x)\rangle+\|\sigma(x)\|_{\mathrm F}^2
    \leq K(1+|x|^2).
    $$

Then there is a continuous $(\mathcal{F}_t)$-adapted process $X$ satisfying

$$
X_t=\xi+\int_0^t b(X_s)\,ds+\int_0^t\sigma(X_s)\,dW_s
\qquad (t\geq 0)
$$

almost surely. It is unique up to indistinguishability among continuous $(\mathcal{F}_t)$-adapted solutions on this filtered space driven by the same $W$ from the same $\xi$.

## Depends on

- [Multidimensional Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Itô integral process](../it-integral/ito-integral-2.md)

## Proof depends on

- [Multidimensional Itô formula with covariation](../it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Itô isometry for progressive integrands](../it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Doob's $L^2$ maximal inequality in continuous time](../../martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)

## Sources

- C. Prévôt and M. Röckner, *A Concise Course on Stochastic Partial Differential Equations*, Lecture Notes in Mathematics 1905, Springer, 2007, [doi:10.1007/978-3-540-70781-3](https://doi.org/10.1007/978-3-540-70781-3): Chapter 3, Theorem 3.1.1 and its proof in Section 3.2, pp. 44–53. The statement here is the deterministic, time-homogeneous specialization of their finite-dimensional theorem.
