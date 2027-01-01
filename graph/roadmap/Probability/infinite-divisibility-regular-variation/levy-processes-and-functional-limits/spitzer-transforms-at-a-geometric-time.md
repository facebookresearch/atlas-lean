# Spitzer transforms of random-walk extrema at a geometric time

Let $S_0=0$ and $S_n=Y_1+\cdots+Y_n$ for $n\ge 1$, where the $Y_j$ are independent,
identically distributed real random variables. Fix $0<r<1$. Let $N$ be independent of
$\sigma(Y_j:j\ge 1)$ with $\mathbb P(N=n)=(1-r)r^n$ for integers $n\ge 0$.
Thus $N+1$ has the geometric law counting trials through the first success, with success
probability $1-r$.

For $\varepsilon\in\{1,-1\}$ put $H_\varepsilon=\max_{0\le j\le N}\varepsilon S_j$:
the maximum for $\varepsilon=1$ and the negative of the minimum for $\varepsilon=-1$.
Sato's discrete factors (Lemma 45.6, (45.16)) take the following form in the complex
Laplace convention of Spitzer's identity. For every $z\in\mathbb C$ with
$\operatorname{Re}z\ge 0$,

$$
\mathbb E e^{-zH_\varepsilon}
=\exp\!\left(\sum_{k=1}^\infty \frac{r^k}{k}\,
\mathbb E\left[(e^{-z\varepsilon S_k}-1)\mathbf 1_{\{\varepsilon S_k>0\}}\right]\right).
$$

The series converges absolutely. The walk may revisit a maximum or minimum;
when $N=0$ both extrema are zero.

## Depends on

- [Partial sums of a random walk](../../random-walks/drift-and-oscillation-of-random-walks/random-walk-partial-sum.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md), for the increments and for the pair consisting of $N$ and the entire increment sequence
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [A geometric measure on the number of failures](../../distributions/discrete/the-geometric-law-counting-failures-before-succe/a-geometric-measure-on-the-number-of-failures.md), for $N$
- [Geometric number of trials](../../distributions/discrete/geometric-distribution/geometric-trials-pmf.md), for $N+1$
- [Indicator function](../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Spitzer's combinatorial identity for random-walk maxima](../../random-walks/fluctuations-and-first-passage/first-passage-and-arcsine-universality/fluctuation-theory-and-sparre-andersen/spitzer-baxter-combinatorial-identity.md)
- [Integration of bounded functions of independent variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/integral-comp-eq-integral-integral-of-in.md)
- [Geometric mixture formula](../../distributions/discrete/the-geometric-law-counting-failures-before-succe/geometric-mixture-formula.md), for the mixture of fixed-time transforms with success probability $1-r$
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for bounded partial sums of the mixture
- [Power series for the real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/power-series-for-the-real-logarithm.md), for $-\log(1-r)$
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Addition law for the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)

## Sources

- K. Sato, [*Lévy Processes and Infinitely Divisible Distributions*](https://www.cmat.edu.uy/~mordecki/digital-library/Sato_LevyProcessesInfinitelyDivisibleDistributions_1999.pdf), Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), Chapter 9, Theorem 45.2(ii), p. 334, (45.2)–(45.3), for the two integral representations; their Lévy measures are the two open-half-line restrictions of the time mixture in (45.4). Theorem 45.7 and Corollary 45.8, p. 341, with (45.7)–(45.8), for identification of the factors with the extrema. Lemma 45.6, p. 337, (45.16), contains the discrete transforms; the proof of Theorem 45.7, pp. 344–345, gives the compound Poisson passage and the weighted convergence.
