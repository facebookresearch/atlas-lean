# Dyadic approximation of Lévy extrema at an exponential time

Let $X=(X_t)_{t\ge 0}$ be a real Lévy process starting at zero, with càdlàg paths.
Let $T$ have density $q e^{-qt}$ on $t>0$, where $q>0$, and suppose $\sigma(T)$ is
independent of $\sigma(X_t:t\ge 0)$. For integers $n\ge 0$ put $h_n=2^{-n}$,
$N_n=\lfloor T/h_n\rfloor$ and $r_n=e^{-qh_n}$.

For each $n$, the sampled process $(X_{kh_n})_{k\ge 0}$ is a random walk with independent
increments of common law that of $X_{h_n}$. It is independent of $N_n$, and
$\mathbb P(N_n=k)=(1-r_n)r_n^k$ for every integer $k\ge 0$.
Almost surely, for both $\varepsilon\in\{1,-1\}$,

$$
\max_{0\le k\le N_n}\varepsilon X_{kh_n}
\ \uparrow\ \sup_{0\le t\le T}\varepsilon X_t
\qquad(n\to\infty),
$$

where the maximum runs over integers. The supremum includes the terminal value $X_T$
with the indicated sign.

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Partial sums of a random walk](../../random-walks/drift-and-oscillation-of-random-walks/random-walk-partial-sum.md)
- [Geometric number of trials](../../distributions/discrete/geometric-distribution/geometric-trials-pmf.md)
- [Exponential law](../../stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Distribution function of the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md)
- [The coordinate σ-algebra on Skorokhod space](../../convergence-of-measures/skorokhod-space/borel-sigma-algebra-of-d-equals-the-coordinate-s.md)
- [Integration of bounded functions of independent variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/integral-comp-eq-integral-integral-of-in.md)
- [Measurability of pointwise limits](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)

## Expansion

- Joint measurability of path evaluation on càdlàg paths.
- Joint measurability of the left limit at positive times on càdlàg paths.
- Almost sure continuity of $X$ at the independent time $T$.

## Sources

- The dyadic approximation is derived here. For the exponential horizon and extrema conventions: [K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), Chapter 9 (Theorem 45.7 and Corollary 45.8, p. 341)][sato1999levy] (not read; unverified).

[sato1999levy]: https://www.cmat.edu.uy/~mordecki/digital-library/Sato_LevyProcessesInfinitelyDivisibleDistributions_1999.pdf
