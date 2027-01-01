# Adapted pathwise limits of elementary integrals before augmentation

Let $M$ be a real martingale on $[0,T]$ with almost surely continuous paths and $\mathbb E M_T^2\lt\infty$, where $0\le T\lt\infty$. Use the given filtration $(\mathcal F_t)$, without assuming completeness or right continuity. Let $A=\langle M\rangle$ be its adapted bracket starting at zero. For real progressive $H$ of finite squared norm

$$
\|H\|_{M,T}^2=\mathbb E\int_{(0,T]} H_s^2\,dA_s,
$$

identify integrands whose difference has norm zero. Let $H^{(n)}$ be any sequence of elementary integrands converging to $H$ in this norm. Write $I^{(n)}_t=\int_0^t H^{(n)}\,dM$ for their elementary integrals.

There is an $(\mathcal F_t)$-adapted square-integrable martingale $I(H)$ starting at zero, with almost surely continuous paths, such that

$$
\lim_{n\to\infty}\mathbb E\left[\sup_{0\le t\le T}|I^{(n)}_t-I_t(H)|^2\right]=0,
\qquad
\mathbb E[I_t(H)^2]=\mathbb E\int_{(0,t]} H_s^2\,dA_s\quad(0\le t\le T).
$$

Use the measurable version of the supremum over a fixed countable dense set containing the endpoints. It agrees with the path supremum on the common event of continuity. The limit can be represented at each time $t$ by the scalar limit of a single deterministic subsequence $I^{(n_k)}_t$ if it converges, and zero otherwise. This rule tests convergence at $t$ alone.

The assignment $H\mapsto I(H)=\int_0^\cdot H\,dM$ is linear and independent of the approximating sequence up to indistinguishability, meaning equality at every time outside one null set. If the bracket norm is zero, the integral is indistinguishable from zero.

For a Brownian motion with increments independent of the given past, $A_t=t$ almost surely for all $t$. At each fixed time this integral agrees almost surely with the $L^2$ Itô integral. Any two almost surely continuous modifications are indistinguishable. Fixed-time agreement alone does not identify arbitrary representatives simultaneously at all times.

## Depends on

- [Backward bracket averages give original-filtration elementary approximants](backward-bracket-averages-give-original-filtration-elementary-approximants.md): the bracket, the norm and existence of approximants.
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Elementary integrand](elementary-integrand.md)
- [Elementary stochastic integral against a continuous square-integrable martingale and its isometry](elementary-stochastic-integral-against-a-continu.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Itô integral as an element of $L^2$](ito-integral-l2.md)
- [Itô integral process](ito-integral-2.md)

## Proof depends on

- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Taking out what is known](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Doob's L² maximal inequality, finite horizon](../../martingales/doob-s-maximal-inequalities/doob-sq-maximal-ineq.md)
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Uniform limits of continuous functions are continuous](../../../Topology/uniform-spaces/uniform-limit-theorem.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Itô integral of an elementary integrand](ito-integral.md)
- [Density of elementary integrands](is-ito-approximable-of-is-progressive.md): the Lebesgue-time case.
- [The Itô integral is well defined](tendsto-to-l2-ito-integral.md)
- [Continuous modification of the Itô integral](ito-integral-continuous-modification.md)

## Expansion

- Compare the fixed-time limit with [the extension under the usual conditions](square-integrable-stochastic-integral-usual-conditions.md). Adaptedness to a completed filtration does not by itself give adaptedness to the original filtration.
- Distinguish convergence in the expected squared supremum from agreement almost surely at a single time.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Sec. 3.2 (not read; unverified), for the Brownian setting.
- A. Eberle, [*Introduction to Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/IntroStoAn1819/IntroStochAnalysis201819.pdf#page=104), Bonn lecture notes, 15 April 2019, §5.1, remark after Lemma 5.2, p. 100 (not read; unverified), for the filtration issue; §5.2, (5.17)–(5.18) and the Brownian case, p. 104 (not read; unverified), for the integral convention.
- The main result is derived here.
