# Weighted Riemann sums for the laws of a Lévy process

Let $X=(X_t)_{t\ge 0}$ be a real Lévy process starting at zero and let $q>0$.
Suppose $f:\mathbb R\to\mathbb C$ is continuous and $|f(x)|\le C\min(1,|x|)$ for
all $x\in\mathbb R$ and some finite $C\ge 0$. Then

$$
\lim_{h\downarrow 0}\sum_{k=1}^\infty \frac{e^{-qkh}}{k}\,\mathbb E f(X_{kh})
=\int_0^\infty \frac{e^{-qt}}{t}\,\mathbb E f(X_t)\,dt.
$$

The integral and each series for $h>0$ converge absolutely, even with $f$ replaced by $|f|$.
More precisely, there is a finite $K\ge 0$ independent of $h$ such that, for all $h,t>0$,
with $u=h\lceil t/h\rceil$,

$$
\frac{e^{-qu}}{u}\,\mathbb E |f(X_u)|\le K\frac{e^{-qt}}{\sqrt t}.
$$

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Lévy–Itô path decomposition](levy-ito-path-decomposition.md)
- [Poisson random measure of jumps of a Lévy process](poisson-random-measure-of-levy-jumps.md)
- [Dominated convergence along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

- The small-time bound $\mathbb E\min(1,|X_t|)=O(\sqrt t)$ as $t\downarrow 0$, without any moment assumption on the large jumps.

## Sources

- The Riemann-sum limit and uniform bound are derived here. For the time weight: [K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), Chapter 9 (Theorem 45.2(ii), p. 334, (45.2)–(45.4))][sato1999levy] (not read; unverified).

[sato1999levy]: https://www.cmat.edu.uy/~mordecki/digital-library/Sato_LevyProcessesInfinitelyDivisibleDistributions_1999.pdf
