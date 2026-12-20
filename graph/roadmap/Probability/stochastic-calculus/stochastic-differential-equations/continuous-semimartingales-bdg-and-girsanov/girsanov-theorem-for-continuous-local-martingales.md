# Girsanov–Meyer theorem for continuous local martingales

Under the change of measure $d\mathbb{Q} = \mathcal{E}(L)_T\, d\mathbb{P}$ on $\mathcal{F}_T$ (absolutely continuous, and equivalent when $T < \infty$), every continuous $\mathbb{P}$-local martingale $M$ shifts to the continuous $\mathbb{Q}$-local martingale $M - \langle M, L \rangle$.

Let $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})$ satisfy the usual conditions, fix $T \in (0, \infty]$, and let $L$ be a continuous $\mathbb{P}$-local martingale with $L_0 = 0$ such that the Doléans–Dade exponential $Z_t = \mathcal{E}(L)_t$ is a uniformly integrable $\mathbb{P}$-martingale on $[0, T]$ (for $T < \infty$, equivalently $\mathbb{E}[Z_T] = 1$). Define the probability measure $\mathbb{Q} \ll \mathbb{P}$ on $\mathcal{F}_T$ by $d\mathbb{Q} = Z_T\, d\mathbb{P}$; it is equivalent to $\mathbb{P}$ when $T < \infty$, or more generally when $Z_T > 0$ almost surely. Then:

1. For every continuous $\mathbb{P}$-local martingale $M$ on $[0, T]$, the process

    $$
    \tilde{M}_t := M_t - \langle M, L \rangle_t, \qquad 0 \le t \le T,
    $$

    is a continuous $\mathbb{Q}$-local martingale.

2. For any two continuous $\mathbb{P}$-local martingales $M, N$, the quadratic covariation is invariant under the change of measure: $\langle \tilde{M}, \tilde{N} \rangle = \langle M, N \rangle$ almost surely.

3. In particular, if $B$ is a $d$-dimensional $(\mathcal{F}_t)$-Brownian motion under $\mathbb{P}$ and $L_t = \int_0^t \theta_s \cdot dB_s$ with $\mathbb{E}[\mathcal{E}(L)_T] = 1$, then $W_t = B_t - \int_0^t \theta_s\, ds$ is a $d$-dimensional Brownian motion on $[0, T]$ under $\mathbb{Q}$ by Lévy's characterization.

## Depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Doléans–Dade stochastic exponential of a continuous local martingale](doleans-dade-stochastic-exponential.md)

## Proof depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Itô's formula for continuous semimartingales with bounded derivatives](../../it-s-formula/ito-formula-for-continuous-semimartingales-bound.md)
- [Lévy's characterization of multidimensional Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)
- [Optional stopping theorem in continuous time](../../../martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Doléans–Dade stochastic exponential of a continuous local martingale](doleans-dade-stochastic-exponential.md)
- [Kunita–Watanabe inequality for continuous local martingales](kunita-watanabe-inequality.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter VIII, Section 1, Theorem 1.4 and Theorem 1.7.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 3, Section 3.5, Theorem 3.5.1.
