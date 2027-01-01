# Backward bracket averages give original-filtration elementary approximants

On a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t),\mathbb P)$ let $M$ be a real martingale on $[0,T]$, with $0\le T\lt\infty$, almost surely continuous paths and $\mathbb E M_T^2\lt\infty$. No completeness or right continuity of the filtration is required.

The quadratic variation $A=\langle M\rangle$ admits a version adapted to this filtration. It starts at zero, is continuous and nondecreasing almost surely, satisfies $\mathbb E A_T\lt\infty$ and makes $M^2-A$ a martingale. Use its pathwise Stieltjes measure on $(0,T]$ to define

$$
\|H\|_{M,T}^2=\mathbb E\int_{(0,T]}|H_s|^2\,dA_s.
$$

Identify processes whose difference has seminorm zero. A real process $H$ is progressive if its restriction to each $[0,t]\times\Omega$ is measurable for $\mathcal B([0,t])\otimes\mathcal F_t$.

For bounded progressive $H$ and each positive integer $n$, the backward averages

$$
B^{(n)}_t=n\int_{(0,t]}\mathbf 1_{\{A_t-1/n\lt A_s\le A_t\}}H_s\,dA_s
$$

admit bounded progressive versions with almost surely continuous paths. The factor is $n$ even when $A_t\lt 1/n$, with zero contribution from negative clock times. Then $\|B^{(n)}-H\|_{M,T}\to0$. For fixed $n$, the elementary processes taking the value $B^{(n)}_{t_i}$ on each $(t_i,t_{i+1}]$ of a deterministic partition of $[0,T]$ converge to $B^{(n)}$ in the same seminorm as the mesh tends to zero.

Every progressive $H$ of finite seminorm, bounded or not, is a limit of elementary integrands with bounded $\mathcal F_{t_i}$-measurable coefficients. The clock may be singular or have flat intervals. If $A$ vanishes identically or $T=0$, the seminorm is zero.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Elementary integrand](elementary-integrand.md)
- [The Borel measure induced by a monotone right-continuous function](../../../MeasureTheory/measures/regular-measures/the-measure-associated-to-a-stieltjes-function/the-borel-measure-induced-by-a-monotone-right-co.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): take $p=2$ for the expected bracket measure.

## Proof depends on

- [The usual augmentation is complete and right-continuous](../../martingales/stopping-times-and-martingale-problems/the-usual-augmentation-is-complete-and-right-continuous.md)
- [Martingales and martingale problems are preserved by the usual augmentation](../../martingales/stopping-times-and-martingale-problems/martingales-and-martingale-problems-are-preserve.md)
- [Quadratic variation of continuous local martingales](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md): apply to $M-M_0$ after augmentation.
- [Integrability of the bracket on a finite horizon](../../martingales/quadratic-variation-of-continuous-local-martingales/bracket-integrability-on-a-finite-horizon.md)
- [The bracket as a limit along nested partitions](../../martingales/quadratic-variation-of-continuous-local-martingales/bracket-limit-along-nested-partitions.md)
- [First Borel–Cantelli lemma for outer measures](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md): for measurability of the restricted clock measures.
- [Joint measure of a measure and a kernel](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measure-kernel-product.md)
- [Measurability of a parameter-dependent kernel integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md)
- [Lebesgue differentiation theorem for doubling measures](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): apply to Lebesgue measure in clock time, not to the random bracket measure.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Truncation of a progressive process is progressive](truncation.md)

## Expansion

- Recover the bracket from squared increments measured up to each time in the original filtration.
- Change variables to bracket time and approximate the averages on deterministic partitions.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Sec. 3.2 (not read; unverified), for the Brownian setting.
- A. Eberle, [*Introduction to Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/IntroStoAn1819/IntroStochAnalysis201819.pdf#page=104), Bonn lecture notes, 15 April 2019, §5.1, remark after Lemma 5.2, p. 100 (not read; unverified), for the filtration issue; §5.2, (5.17)–(5.18) and the Brownian case, p. 104 (not read; unverified), for the bracket norm.
- The main result is derived here.
