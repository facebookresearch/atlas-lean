# Measure of a box in a finite product

Let $I$ be a finite index set. For each $i \in I$, let $\mu_i$ be a σ-finite measure on a measurable space $X_i$.
Write $\mu = \bigotimes_{i \in I} \mu_i$ for the product measure on $\prod_{i \in I} X_i$ with the product σ-algebra.
For arbitrary subsets $A_i \subseteq X_i$,

$$
\mu\Big(\prod_{i \in I} A_i\Big) = \prod_{i \in I} \mu_i(A_i).
$$

On sets that need not be measurable, the measures denote outer measures. The product on the right is taken in
$[0,\infty]$ with $0 \cdot \infty = 0$. When $I$ is empty, the box is the whole one-point space and both sides are $1$.

## Sources

- [Mathlib, `MeasureTheory.Measure.pi_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Pi.lean#L290-L293).
