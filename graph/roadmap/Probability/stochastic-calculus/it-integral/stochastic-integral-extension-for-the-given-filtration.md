# Extension of the stochastic integral against a continuous square-integrable martingale to $L^2(d\langle M\rangle\otimes d\mathbb P)$

Let $M$ be a continuous $(\mathcal F_t)$-martingale on $[0,T]$ with $\mathbb E M_T^2<\infty$, so $\mathbb E\langle M\rangle_T<\infty$. Let $H$ be an $(\mathcal F_t)$-progressive process with

$$\mathbb E\int_0^TH_s^2\,d\langle M\rangle_s<\infty .$$

Then $H$ is the limit in $L^2(d\langle M\rangle\otimes d\mathbb P)$ on $(0,T]\times\Omega$ of [elementary integrands](elementary-integrand.md) $H^{(n)}$. For any such sequence, the [elementary integrals](elementary-stochastic-integral-against-a-continu.md) $\int_0^\cdot H^{(n)}\,dM$ converge in $L^2(\mathbb P)$ uniformly on $[0,T]$, and the limit $\int_0^\cdot H\,dM$ does not depend on the sequence up to indistinguishability. It is a continuous square-integrable martingale on $[0,T]$, linear in $H$, with

$$\mathbb E\Bigl[\Bigl(\int_0^tH\,dM\Bigr)^2\Bigr]=\mathbb E\int_0^tH_s^2\,d\langle M\rangle_s,\qquad0\le t\le T .$$

## Depends on

- [Elementary stochastic integral against a continuous square-integrable martingale and its isometry](elementary-stochastic-integral-against-a-continu.md)
- [Elementary integrand](elementary-integrand.md)
- [Filtrations and progressive processes](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [The space of $L^p$ functions](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [The square-integrable stochastic integral under the usual conditions](square-integrable-stochastic-integral-usual-conditions.md)
- [Density of elementary integrands for Brownian motion](is-ito-approximable-of-is-progressive.md)
- [Itô integral of an elementary integrand](ito-integral.md)
- [The Itô integral is well defined](tendsto-to-l2-ito-integral.md)
- [Continuous modification of the Itô integral](ito-integral-continuous-modification.md)

## Expansion

The statement above does not impose the usual conditions on the given filtration. The [extension under the usual conditions](square-integrable-stochastic-integral-usual-conditions.md) does. The remaining question is how to obtain density with coefficients measurable in the original filtration and an adapted continuous representative there, not just after augmentation. Eberle's remark after Lemma 5.2 warns that the continuous representative constructed using the completed filtration need not be adapted to the original one.

For Brownian motion the comparison must distinguish agreement almost surely at each fixed time with the $L^2$ integral from indistinguishability of continuous modifications. The bracket measure in this case uses Lebesgue time.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Sec. 3.2 (not read; unverified).
- A. Eberle, [*Introduction to Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/IntroStoAn1819/IntroStochAnalysis201819.pdf#page=104), Bonn lecture notes, 15 April 2019, §5.1, remark after Lemma 5.2, p. 100, for the filtration issue; §5.2, (5.17)–(5.18) and the Brownian case, p. 104.
