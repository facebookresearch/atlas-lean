# Fatou's lemma

Let $(X, \mathcal{M}, \mu)$ be a [measure](../../../measures/measures-and-countable-additivity/measures/measure.md) space and let $f_1, f_2, \ldots \colon X \to [0, \infty]$
be [measurable functions](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md). Define $f \colon X \to [0, \infty]$ by $f(x) = \liminf_{k \to \infty} f_k(x)$. Then $f$ is
measurable and

$$\int f \, d\mu \le \liminf_{k \to \infty} \int f_k \, d\mu,$$

where the [integrals](../lebesgue-integral/lebesgue-integral.md) are Lebesgue integrals.

## Sources

- S. Axler, *Measure, Integration & Real Analysis*, Exercise 17 in Section 3A (version read: the open-access PDF dated 12 June 2026).
- R. F. Bass, *Real Analysis for Graduate Students*, version 5.0, Theorem 7.8, p. 62.
