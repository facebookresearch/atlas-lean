# Itô measure of Brownian excursions whose height exceeds $x$

Itô's Brownian excursion measure gives mass $1/x$ to the excursions whose absolute value exceeds $x$ at some time, for every $x > 0$.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with $B_0 = 0$, let $L^0$ be its local time at $0$ and $(U, \mathcal U)$ its [excursion space](ito-excursion-point-process.md), and let $n$ be [Itô's excursion measure](ito-excursion-theorem-poisson-point-process.md), the intensity of the excursion point process indexed by the inverse local time of $L^0$. Here $L^0$ is the local time for which [Lévy's identity](levy-identity-reflected-brownian-motion-and-local-time.md) holds: $(|B_t|, L^0_t)_{t \ge 0}$ has the law of $(S_t - B_t, S_t)_{t \ge 0}$ with $S_t = \sup_{0 \le s \le t} B_s$. For an excursion $e \in U$ write $\|e\|_\infty = \sup_{u \ge 0} |e(u)|$. Then for every $x > 0$,

$$
n\bigl(\{e \in U : \|e\|_\infty > x\}\bigr) = \frac{1}{x}.
$$

In particular each such set has finite, strictly positive $n$-measure. The statement is for $x > 0$ only.

## Depends on

- [Brownian excursion space and excursion point process](ito-excursion-point-process.md)
- [Itô's theorem on the Poisson point process of Brownian excursions](ito-excursion-theorem-poisson-point-process.md)
- [Lévy's identity for reflected Brownian motion and local time](levy-identity-reflected-brownian-motion-and-local-time.md)

## Proof depends on

- [Lévy's identity for reflected Brownian motion and local time](levy-identity-reflected-brownian-motion-and-local-time.md)
- [Itô's theorem on the Poisson point process of Brownian excursions](ito-excursion-theorem-poisson-point-process.md)
- [Poisson random measure with σ-finite intensity](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Itô's formula for continuous semimartingales with bounded derivatives](../../it-s-formula/ito-formula-for-continuous-semimartingales-bound.md)
- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Optional stopping theorem in continuous time](../../../martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)

## Sources

- L. C. G. Rogers, *Williams' characterisation of the Brownian excursion law: proof and applications*, Séminaire de Probabilités XV, Lecture Notes in Mathematics 850, Springer (1981), 227–250, [Numdam](http://www.numdam.org/item/SPS_1981__15__227_0/), Section 1, equation (2) (the normalisation of local time) and Section 2, Lemma 2.1 (p. 230).
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter XII, Section 4 (not read; unverified).
