# A countable bounded-pointwise core of the graph suffices for a martingale problem

Let $E$ be a metric space and let $A$ and $\mathcal G=\{(f_k,g_k):k\in\mathbb N\}$ be sets of pairs of bounded Borel functions $E\to\mathbb R$. Suppose that for each $(f,g)\in A$ there is a sequence of indices $(k_m)_{m\ge 1}$ such that

$$
\sup_m\bigl(\lVert f_{k_m}\rVert_\infty+\lVert g_{k_m}\rVert_\infty\bigr)<\infty,
\qquad (f_{k_m}(x),g_{k_m}(x))\longrightarrow(f(x),g(x))\quad(x\in E).
$$

Here $\lVert h\rVert_\infty=\sup_{x\in E}|h(x)|$, taken as $0$ on the empty space. The sequence and its bound may depend on the pair. We call $\mathcal G$ a **countable bounded-pointwise core** for $A$; we do not require $\mathcal G\subseteq A$.

Let $X$ be an $E$-valued process on a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t),\mathbb P)$, with time interval $[0,\infty)$ or $[0,T]$ for $T\ge 0$. Suppose $X$ is adapted and its paths are right-continuous with left limits. For each pair $(f,g)$ write

$$
M^{f,g}_t=f(X_t)-f(X_0)-\int_0^t g(X_u)\,du.
$$

If $M^{f_k,g_k}$ is an $(\mathcal F_t)$-martingale for every $k$, then $M^{f,g}$ is an $(\mathcal F_t)$-martingale for every $(f,g)\in A$. Thus $X$ solves the [martingale problem](martingale-problems-generic-definition.md) for $A$ with the same filtration and initial law. Explicitly, each $M^{f,g}$ is adapted and integrable at every time, and for all times $s\le t$ and every bounded $\mathcal F_s$-measurable real random variable $H$,

$$
\mathbb E\!\left[H\left(f(X_t)-f(X_s)-\int_s^t g(X_u)\,du\right)\right]=0.
$$

**Finite-state example.** Let $E$ be finite, $Q$ a rate matrix on $E$, $Qf(i)=\sum_{j\in E}Q(i,j)f(j)$ and $\mathbf 1_i$ the indicator of $\{i\}$. For the graph $A=\{(f,Qf):f\colon E\to\mathbb R\}$ a countable bounded-pointwise core is

$$
\operatorname{span}_{\mathbb Q}\{(\mathbf 1_i,Q\mathbf 1_i):i\in E\}
=\{(q,Qq):q\colon E\to\mathbb Q\}.
$$

Every $(f,Qf)\in A$ is the uniform limit in both coordinates of a sequence from this span. The generating set itself is not a bounded-pointwise core: for each $i\in E$, no sequence of generators converges pointwise to $(2\mathbf 1_i,2Q\mathbf 1_i)$. For $E=\varnothing$ the generating set is empty and the graph and span each consist of the zero pair alone.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)
- [Filtrations and adapted processes](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Rate matrix](../finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)
- [Span of a set of vectors](../../../LinearAlgebra/bases-and-dimension/span.md)

## Proof depends on

- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Measurability of a nonnegative parameter integral](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/measurability-of-a-nonnegative-parameter-integral.md)
- [Integrals of conditional expectations over conditioning events](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Uniqueness of the conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)
- [Dominated convergence along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Rational density in an Archimedean ordered field](../../../SetTheory/number-systems/archimedean-property-of-the-real-line/rational-density.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Ch. 4 (bounded-pointwise closure of generators).
- Mathlib, [countability of the rationals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/Rat.lean#L29), [countability of finite products of countable sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Countable.lean#L300-L302) and [continuity of matrix-vector multiplication](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/Matrix.lean#L177-L180).
