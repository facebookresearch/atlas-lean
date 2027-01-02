# Localized Itô integral and integrals up to stopping times

Let $B$ be a Brownian motion with respect to $(\mathcal F_t)$ and $H$ an $(\mathcal F_t)$-progressive process with

$$\int_0^tH_u^2\,du<\infty\quad\text{almost surely, for every }t\ge0 .$$

Put $\tau_n=\inf\{t\ge0:\int_0^tH_u^2\,du\ge n\}$, a sequence of stopping times increasing to $+\infty$ almost surely. The processes $H\mathbf 1_{[0,\tau_n]}$ satisfy $\mathbb E\int_0^\infty H_u^2\mathbf 1_{[0,\tau_n]}(u)\,du\le n$, so their Itô integrals are defined and have [continuous versions](ito-integral-continuous-modification.md) $I^{(n)}$; these are consistent, $I^{(n)}_t=I^{(m)}_t$ for $t\le\tau_n$ and $n\le m$, almost surely. The localized Itô integral

$$\int_0^tH\,dB=I^{(n)}_t\qquad\text{on }\{t\le\tau_n\}$$

is a well-defined continuous local martingale, localized by $(\tau_n)$. For every stopping time $\tau$,

$$\int_0^{t\wedge\tau}H\,dB=\int_0^tH\mathbf 1_{[0,\tau]}\,dB\qquad\text{for all }t,\ \text{almost surely}.$$

If $\mathbb E\int_0^tH_u^2\,du<\infty$ for every $t$, the localized integral agrees almost surely with the square-integrable [Itô integral](ito-integral-2.md).

## Depends on

- [Continuous modification of the Itô integral](ito-integral-continuous-modification.md)
- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Itô integral process](ito-integral-2.md)

## Proof depends on

- [Adaptedness of the ordinary time integral](../ordinary-integrals-of-progressive-processes/adapted-time-integral.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Density of elementary integrands](is-ito-approximable-of-is-progressive.md)
- [Itô integral process is a version of the $L^2$ integral](ito-integral-ae-eq.md)
- [Locality of the $L^2$ Itô integral](ito-integral-l2-congr.md)
- [Stopping a square-integrable Itô integral](stopping/stopping-rule.md)
- [Stabilization of Itô integrals on a finite horizon](stopping/finite-horizon-localization.md)
- [Martingale property for progressive integrands](martingale-ito-integral-of-is-progressiv.md)

## Expansion

A full proof page must still establish:

- The stopping-time property of $\tau_n$, including the treatment of exceptional paths, and the bound $\mathbb E\int_0^\infty H_u^2\mathbf 1_{[0,\tau_n]}(u)\,du\le n$.
- The passage from finite horizons to $[0,\infty)$: $\tau_n\uparrow\infty$ almost surely and the consistent versions define one continuous process.
- The local-martingale property and the stopping identity for the localized integral.
- Agreement with the square-integrable integral under the integrability hypothesis.

## Sources

- S. P. Lalley, [*Notes on the Itô Calculus*](https://www.stat.uchicago.edu/~lalley/Courses/385/ItoIntegral.pdf), University of Chicago, Statistics 385, November 14, 2016, §§1.4–1.5, Proposition 6, Corollary 1 and Proposition 7, pp. 9–10 (the square-integrable stopping rule and consistency on finite horizons).

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Sec. 3.2.D (localization).
