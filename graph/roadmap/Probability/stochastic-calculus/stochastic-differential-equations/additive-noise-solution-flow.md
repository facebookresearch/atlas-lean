# Continuous solution flow for an SDE with additive noise

Let $n,m\ge 1$, let $b:\mathbb R^n\to\mathbb R^n$ be globally Lipschitz, and let $\Sigma\in\mathbb R^{n\times m}$ be constant. Let $\Omega$ be the space of continuous paths $w:[0,\infty)\to\mathbb R^m$ with $w(0)=0$. Equip it with Wiener measure, the law of standard $m$-dimensional Brownian motion. Write $W_t(w)=w(t)$ and $(\theta_t w)(u)=w(t+u)-w(t)$ for $t,u\ge 0$.

There is a family $X^x$, $x\in\mathbb R^n$, of strong solutions on this space of

$$
X^x_t=x+\int_0^t b(X^x_s)\,ds+\Sigma W_t,\qquad t\ge 0,
$$

such that $x\mapsto X^x(w)$ is continuous for every $w$, with uniform convergence on compact time intervals on the space of solution paths. Almost surely the restart identity

$$
X^x_{t+s}(w)=X^{X^x_t(w)}_s(\theta_t w)
$$

holds simultaneously for all $x\in\mathbb R^n$ and $s,t\ge 0$.

## Depends on

- [Multidimensional Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Strong solutions of multidimensional Lipschitz SDEs for arbitrary initial laws](lipschitz-sde-arbitrary-initial-law.md)

## Proof depends on

- [Itô integral of a single-step integrand](../it-integral/ito-integral-indicator-ioc.md), for constant integrands.
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md), for the equation of $X^x-\Sigma W$ at fixed noise path.
- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md), for continuous dependence.

## Sources

- A. Eberle, [*Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn15/StochasticAnalysisComplete.pdf#page=451), University of Bonn lecture notes, February 20, 2016, §12.6, (12.6.1)–(12.6.3), pp. 446–447, and Theorem 12.22(1)–(2), (12.6.12)–(12.6.13), pp. 451–452. Here the diffusion coefficient is constant and the shift includes the recentering in (12.6.13).
