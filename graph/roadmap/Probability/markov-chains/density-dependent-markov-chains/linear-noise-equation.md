# The linear noise equation

Let $T>0$, let $A\colon[0,T]\to\mathbb R^{d\times d}$ be continuous and $a=\max_t\lVert A(t)\rVert$.

1. For every bounded Borel function $z\colon[0,T]\to\mathbb R^d$ there is exactly one bounded Borel function $v=S(z)$ with

    $$
    v(t)=z(t)+\int_0^tA(s)\,v(s)\,ds\qquad(0\le t\le T).
    $$

    The map $S$ is linear, maps continuous functions to continuous functions and càdlàg functions to càdlàg functions, and $\sup_t|S(z)(t)|\le e^{aT}\sup_t|z(t)|$.

2. Let $\Lambda\subset\mathbb R^d$ be finite, let $b_l\colon[0,T]\to[0,\infty)$, $l\in\Lambda$, be continuous, and put $G(t)=\sum_{l\in\Lambda}l\,l^{\mathsf T}b_l(t)$ and $\tau_l(t)=\int_0^tb_l(s)\,ds$. Let $W$ be a [standard $d$-dimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md), let $(B_l)_{l\in\Lambda}$ be independent real Brownian motions, and let $V_0$ be a random vector in $\mathbb R^d$ that is independent of $W$ and of $(B_l)_l$. The linear stochastic differential equation

    $$
    dV_t=A(t)\,V_t\,dt+G(t)^{1/2}\,dW_t,\qquad V(0)=V_0,
    $$

    has a solution with continuous paths on $[0,T]$, unique up to indistinguishability, namely $V=S\bigl(V_0+\int_0^{\cdot}G(s)^{1/2}dW_s\bigr)$, and $V$ has the same law in $C([0,T],\mathbb R^d)$ as

    $$
    S\Bigl(V_0+\sum_{l\in\Lambda}l\,B_l\circ\tau_l\Bigr).
    $$

    Given $V_0$, the process $V$ is Gaussian. It is Gaussian if $V_0$ is Gaussian or deterministic, and centred if $V_0=0$.

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Wiener integrals of deterministic integrands are Gaussian](../../stochastic-calculus/it-integral/wiener-integrals-of-deterministic-integrands-are-gaussian.md)

## Expansion

A good expansion gives a page for the first item, with the formula for $S$ through the fundamental matrix of $\dot y=A(t)y$, and one for the comparison of the two Gaussian drivers through their covariances. Compare with the limit equation in T. G. Kurtz, *Approximation of Population Processes*, SIAM (1981); the place is to be found.

## Sources

- The form given here and its proof are derived here.
