# Exchanging two almost-everywhere quantifiers

Let $X$ and $Y$ be measurable spaces with s-finite measures $\mu$ and $\nu$, respectively. Each measure is thus a countable sum of finite measures. Suppose the set of pairs $(x,y)$ satisfying a property $P(x,y)$ is measurable in the product σ-algebra.

Then the following are equivalent:

- For $\mu$-almost every $x$, the property $P(x,y)$ holds for $\nu$-almost every $y$.
- For $\nu$-almost every $y$, the property $P(x,y)$ holds for $\mu$-almost every $x$.

## Sources

- [Mathlib, `MeasureTheory.Measure.ae_ae_comm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L732-L736).
