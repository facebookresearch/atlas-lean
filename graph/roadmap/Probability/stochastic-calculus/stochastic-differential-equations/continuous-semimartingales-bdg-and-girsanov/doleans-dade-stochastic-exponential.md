# Doléans–Dade stochastic exponential of a continuous local martingale

For a continuous local martingale $M$ with $M_0 = 0$, the Doléans–Dade stochastic exponential is defined as the process $\mathcal{E}(M)_t = \exp(M_t - \frac{1}{2}\langle M \rangle_t)$.

Let $M$ be a continuous local martingale with $M_0 = 0$ on a filtered probability space satisfying the usual conditions, and let $\langle M \rangle$ be its quadratic variation. The **Doléans–Dade stochastic exponential** of $M$ is the strictly positive continuous process

$$
\mathcal{E}(M)_t := \exp\left(M_t - \frac{1}{2}\langle M \rangle_t\right), \qquad t \ge 0.
$$

By Itô's formula, $\mathcal{E}(M)$ is a continuous local martingale satisfying the linear stochastic integral equation $\mathcal{E}(M)_t = 1 + \int_0^t \mathcal{E}(M)_s\, dM_s$ and is strictly positive; hence by Fatou's lemma it is always a nonnegative supermartingale with $\mathbb{E}[\mathcal{E}(M)_t] \le 1$ for all $t \ge 0$, and it is a true martingale on $[0, T]$ if and only if $\mathbb{E}[\mathcal{E}(M)_T] = 1$.

## Depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Stochastic integral against a continuous local martingale](../../it-integral/stochastic-integral-against-continuous-local-mar.md)

## Proof depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Stochastic integral against a continuous local martingale](../../it-integral/stochastic-integral-against-continuous-local-mar.md)
- [Itô's formula for continuous semimartingales with bounded derivatives](../../it-s-formula/ito-formula-for-continuous-semimartingales-bound.md)
- [Exponential martingale for bounded integrands](../../it-s-formula/exponential-martingale-for-bounded-integrands.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter VIII, Section 1, Proposition 1.1 and Chapter IV, Section 3.
- J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in Mathematics 274, Springer (2016), [Springer](https://link.springer.com/book/10.1007/978-3-319-31089-3), Chapter 5, Proposition 5.11.
