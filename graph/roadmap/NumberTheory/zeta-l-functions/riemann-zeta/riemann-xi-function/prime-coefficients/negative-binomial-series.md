# Negative-binomial series in a normed division ring

Let $K$ be a normed division ring, $q\in K$ with $\lVert q\rVert<1$, and
$j\ge0$ an integer. Then

$$
\sum_{r\ge0}\binom{r+j}{j}q^r=\frac{1}{(1-q)^{j+1}}.
$$

The binomial coefficients are mapped from the natural numbers into $K$.
Convergence here means that the sums over finite subsets of the nonnegative
integers, ordered by inclusion, tend to the displayed value.

## Sources

- Mathlib, [`hasSum_choose_mul_geometric_of_norm_lt_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Normed.lean#L587-L589), with the [division ring assumption](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Normed.lean#L515-L517) and the [default meaning of `HasSum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Defs.lean#L89-L107).
