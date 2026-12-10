# Uniqueness of the canonical decomposition of a continuous semimartingale

Every continuous semimartingale $X$ admits a decomposition $X = X_0 + M + A$ into a continuous local martingale $M$ and a continuous adapted finite-variation process $A$ with $M_0 = A_0 = 0$, and this decomposition is unique up to indistinguishability.

Let $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})$ be a filtered probability space satisfying the usual conditions. Suppose a continuous adapted process $X$ admits two representations $X = X_0 + M + A = X_0 + \tilde{M} + \tilde{A}$, where $M, \tilde{M}$ are continuous local martingales with $M_0 = \tilde{M}_0 = 0$ and $A, \tilde{A}$ are continuous adapted processes of finite variation on every compact interval $[0, t]$ with $A_0 = \tilde{A}_0 = 0$. Then $M - \tilde{M} = \tilde{A} - A$ is a continuous local martingale of finite variation starting at $0$, which is indistinguishable from the zero process. Hence

$$
\mathbb{P}\bigl(\forall t \ge 0,\; M_t = \tilde{M}_t \text{ and } A_t = \tilde{A}_t\bigr) = 1.
$$

In particular, the quadratic variation $\langle X \rangle := \langle M \rangle$ is unambiguously determined by $X$.

## Depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)

## Proof depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Optional stopping theorem in continuous time](../../../martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter IV, Proposition 1.2 and Definition 1.18.
- J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in Mathematics 274, Springer (2016), [Springer](https://link.springer.com/book/10.1007/978-3-319-31089-3), Chapter 4, Proposition 4.5 and Section 5.1.
