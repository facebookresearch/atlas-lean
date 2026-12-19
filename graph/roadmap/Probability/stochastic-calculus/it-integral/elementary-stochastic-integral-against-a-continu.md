# Elementary stochastic integral against a continuous square-integrable martingale and its isometry

Let $M$ be a continuous $(\mathcal F_t)$-martingale with $\mathbb E M_t^2<\infty$ for every $t$, and let $\langle M\rangle$ be its [quadratic variation process](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md), so that $\mathbb E\langle M\rangle_t<\infty$. Let $H=\sum_{i=0}^{n-1}\xi_i\mathbf 1_{(t_i,t_{i+1}]}$ be an [elementary integrand](elementary-integrand.md): $0\le t_0\le\cdots\le t_n$ and each $\xi_i$ bounded and $\mathcal F_{t_i}$-measurable. Define

$$\int_0^tH\,dM=\sum_{i=0}^{n-1}\xi_i\bigl(M_{t_{i+1}\wedge t}-M_{t_i\wedge t}\bigr),\qquad t\ge0 .$$

Then $t\mapsto\int_0^tH\,dM$ is a continuous square-integrable $(\mathcal F_t)$-martingale, linear in $H$, and

$$\mathbb E\Bigl[\Bigl(\int_0^tH\,dM\Bigr)^2\Bigr]=\mathbb E\int_0^tH_s^2\,d\langle M\rangle_s=\mathbb E\sum_{i=0}^{n-1}\xi_i^2\bigl(\langle M\rangle_{t_{i+1}\wedge t}-\langle M\rangle_{t_i\wedge t}\bigr).$$

For $M$ a Brownian motion, $\langle M\rangle_t=t$ and this is the [Itô integral of an elementary integrand](ito-integral.md) with its isometry.

## Depends on

- [Quadratic variation process $\langle M\rangle$ for continuous local martingales](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Elementary integrand](elementary-integrand.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Stieltjes measure of a non-decreasing right-continuous function](../../../MeasureTheory/measures/lebesgue-stieltjes-measures/stieltjes-measure.md)
- [Itô integral of an elementary integrand](ito-integral.md)

## Proof depends on

- [The elementary stochastic integral against a continuous martingale is a continuous martingale](martingale-property-of-the-elementary-integral.md)
- [Itô isometry for elementary integrands against a martingale with an angle bracket process](ito-isometry-against-a-martingale.md)
- [Doob's $L^2$ maximal inequality in continuous time](../../martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)

## Expansion

A full expansion adds pages for these steps, beyond the pages under Proof depends on.

- The quadratic variation process as an [angle bracket process](angle-bracket-process.md), and the reading of $\langle M\rangle$ when $M_0\ne0$ or the filtration does not satisfy the usual conditions. Lead: A. Eberle, *Introduction to Stochastic Analysis* (version of July 14, 2025), Corollary 4.13 and Theorem 4.14 (p. 61).
- Elementary integrands with repeated times $t_i=t_{i+1}$.
- Square integrability of $\int_0^tH\,dM$. Lead: Eberle, the remark after Theorem 3.7 (p. 35).
- Linearity in $H$. Lead: Eberle, the remark before Lemma 3.5 (p. 32).
- The sum form of the isometry. Lead: Eberle, the proof of Theorem 3.7 (p. 35).

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Sec. 3.2 (integration with respect to continuous square-integrable martingales).
- A. Eberle, *Introduction to Stochastic Analysis*, lecture notes, University of Bonn, version of July 14, 2025, <https://uni-bonn.sciebo.de/s/kzTUFff5FrWGAay> (file `IntroStochAnalysis2025.pdf`), Section 3.2, Definition 3.4, Lemma 3.5 and Theorem 3.7 (pp. 31–35).
