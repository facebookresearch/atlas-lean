# Summing a finite family of series

Let $M$ be a commutative additive monoid with a topology for which addition
is continuous. Let $I,J$ be sets, $S\subseteq I$ finite, and $\mathcal F$ a
filter on the finite subsets of $J$, possibly the improper filter. Take
$f:I\times J\to M$ and $a:I\to M$. If, for every $i\in S$,

$$
\sum_{b\in E} f(i,b)\longrightarrow a(i)\quad(E\to\mathcal F),
$$

then, along the same filter,

$$
\sum_{b\in E}\sum_{i\in S} f(i,b)\longrightarrow \sum_{i\in S}a(i).
$$

The finite family may be empty; empty sums mean the identity $0$ of $M$.

## Sources

- Mathlib, [`hasSum_sum`, the additive version of `hasProd_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean#L335-L342), with its [ambient types](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean#L30-L35) and [continuity assumption](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean#L311).
- Mathlib, [`SummationFilter`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/SummationFilter.lean#L30-L48) and [`HasSum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Defs.lean#L89-L107).
