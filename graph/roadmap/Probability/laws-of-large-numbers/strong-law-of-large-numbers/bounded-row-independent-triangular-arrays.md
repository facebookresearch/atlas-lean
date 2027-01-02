# Strong law for bounded row-independent triangular arrays

Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space and $c\ge0$. For each $n\ge1$ let $Y_{n,1},\dots,Y_{n,n}$ be real random variables on $\Omega$ that are [independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md), have mean $0$ and satisfy $|Y_{n,i}|\le c$ almost surely. Variables in different rows may depend on each other in any way. Then, writing $S_n=\sum_{i=1}^nY_{n,i}$,

$$
\mathbb E\bigl[S_n^4\bigr]\le 3c^4n^2\quad\text{for every }n,\qquad\text{and}\qquad \frac{S_n}{n}\to0\ \text{almost surely.}
$$

## Depends on

- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Independent tuples on disjoint index sets](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independent-tuples-on-disjoint-index-sets.md): one variable is independent of any measurable function of the others.
- Measurable functions of disjoint independent tuples are independent (Mathlib, `ProbabilityTheory.IndepFun.comp`), applied to products and squares built from disjoint sets of row variables.
- [The integral of a product of independent functions](../../foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md): so a term with an index occurring once has mean $0$.
- The fourth power of a finite sum is the sum over quadruples of indices of the products (Mathlib, `Finset.sum_mul_sum`); bounded measurable functions on a probability space are integrable (Mathlib, `MeasureTheory.Integrable.of_bound`); expectation is linear over finite sums (Mathlib, `MeasureTheory.integral_finsetSum`).
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): each surviving term is at most $c^4$, the bound $|Y_{n,i}|\le c$ holding almost surely (Mathlib, `MeasureTheory.integral_mono_ae`).
- [Markov's inequality](../../stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md): applied to $S_n^4$.
- [Reciprocal real powers on the natural numbers](../../../Analysis/sequences-and-series/convergence/convergence-tests/the-threshold-for-convergence-of-a-p-series/reciprocal-real-powers-on-the-natural-numbers.md): $\sum_n n^{-2}<\infty$.
- [First Borel–Cantelli lemma](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Almost sure convergence from shrinking tail bounds](pairwise-independent-events/ae-tendsto-of-ae-eventually-abs-sub-lt.md): from the bounds for $\varepsilon=1/(m+1)$ to convergence.
- [Countable conjunction commutes with almost everywhere](../../bayesian-statistics/dirichlet-process/ae-forall-mem-icc.md): intersecting over $\varepsilon=1/k$.

## Expansion

- Formalize the strong law for bounded row-independent triangular arrays.

## Sources

- The result is derived here.
