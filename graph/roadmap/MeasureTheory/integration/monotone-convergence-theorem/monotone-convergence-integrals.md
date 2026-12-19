# Monotone convergence theorem

Let $(X, \mathcal{M}, \mu)$ be a [measure](../../measures/measures-and-countable-additivity/measures/measure.md) space and let $f_1, f_2, \ldots \colon X \to [0, \infty]$
be [measurable functions](../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) with $f_1(x) \le f_2(x) \le \cdots$ for every $x \in X$. Define
$f(x) = \sup_k f_k(x)$. Then $f_k(x) \to f(x)$ for every $x \in X$, the function $f$ is measurable, and

$$\int f \, d\mu = \lim_{k \to \infty} \int f_k \, d\mu,$$

where the [integrals](../nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md) are Lebesgue integrals and the limit exists in $[0, \infty]$.

## Sources

- S. Axler, *Measure, Integration & Real Analysis*, results 3.11 and 2.53 (version read: the open-access PDF dated 12 June 2026).
- R. F. Bass, *Real Analysis for Graduate Students*, version 5.0, Theorem 7.1, p. 57.
