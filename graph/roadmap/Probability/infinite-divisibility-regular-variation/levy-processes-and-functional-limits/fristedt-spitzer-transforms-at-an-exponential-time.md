# Fristedt–Spitzer formulas for Lévy extrema at an exponential time

Let $X=(X_t)_{t\ge 0}$ be a real Lévy process starting at zero, with càdlàg paths.
Let $T$ have density $q e^{-qt}$ on $t>0$, where $q>0$, and suppose $\sigma(T)$ is
independent of $\sigma(X_t:t\ge 0)$. Write $M=\sup_{0\le t\le T}X_t$ and
$m=\inf_{0\le t\le T}X_t$. Set $H_1=M$ and $H_{-1}=-m$.

For $\varepsilon\in\{1,-1\}$ and $z\in\mathbb C$ with $\operatorname{Re}z\ge 0$,
the Laplace transform is

$$
\mathbb E e^{-zH_\varepsilon}=\exp\!\left(
\int_0^\infty \frac{e^{-qt}}{t}\,
\mathbb E\left[(e^{-z\varepsilon X_t}-1)\mathbf 1_{\{\varepsilon X_t>0\}}\right]dt
\right).
$$

The integral converges absolutely. For real $\xi$, Sato's formulas (Theorems 45.2(ii)
and 45.7 and Corollary 45.8) for the characteristic functions
$\Phi_q^+(\xi)=\mathbb E e^{i\xi M}$ and $\Phi_q^-(\xi)=\mathbb E e^{i\xi m}$ are

$$
\Phi_q^\pm(\xi)=\exp\!\left(\int_0^\infty \frac{e^{-qt}}{t}\,
\mathbb E\left[(e^{i\xi X_t}-1)\mathbf 1_{\{\pm X_t>0\}}\right]dt\right).
$$

The second factor is for the **signed infimum**, not its negative. For the product,
see the [Wiener–Hopf factorization](wiener-hopf-factorization-for-real-levy-processes.md)
and [splitting at the supremum](splitting-at-the-supremum-at-an-exponential-time.md).

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Exponential law](../../stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Characteristic function of a measure](../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Indicator function](../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Spitzer transforms of random-walk extrema at a geometric time](spitzer-transforms-at-a-geometric-time.md)
- [Dyadic approximation of Lévy extrema at an exponential time](dyadic-approximation-of-levy-extrema.md)
- [Weighted Riemann sums for the laws of a Lévy process](weighted-riemann-sums-for-levy-laws.md)
- [Dominated convergence along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Value of the complex exponential at zero](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [A function with a derivative at a point is continuous there](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md)
- [The composite of two continuous maps is continuous](../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-maps-composite-continuous.md)
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Bounding displacement by elapsed time](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/geometry-and-regularity-of-first-derivatives/mean-value-bound-on-a-segment/bounding-displacement-by-elapsed-time.md)

## Sources

- K. Sato, [*Lévy Processes and Infinitely Divisible Distributions*](https://www.cmat.edu.uy/~mordecki/digital-library/Sato_LevyProcessesInfinitelyDivisibleDistributions_1999.pdf), Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), Chapter 9, Theorem 45.2(ii), p. 334, (45.2)–(45.3), for the two integral representations; their Lévy measures are the two open-half-line restrictions of the time mixture in (45.4). Theorem 45.7 and Corollary 45.8, p. 341, with (45.7)–(45.8), for identification of the factors with the extrema. Lemma 45.6, p. 337, (45.16), contains the discrete transforms; the proof of Theorem 45.7, pp. 344–345, gives the compound Poisson passage and the weighted convergence.
- Further reading carried from the retired node: J. Bertoin, [*Lévy Processes*](https://www.cambridge.org/9780521646321), Cambridge Tracts in Mathematics 121, Cambridge University Press (1996), Chapter VI, §2, Theorem 5, pp. 165–167.
