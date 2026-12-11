# The extended order of a Hahn series

Let $\Gamma$ be a partially ordered set and $R$ a set with a distinguished zero. For a Hahn series $x$, its support $S$ consists of the exponents whose coefficients in $R$ are nonzero. Every infinite sequence in $S$ has a pair of positions $i<j$ with the earlier exponent less than or equal to the later one.

The extended order $v(x)$ belongs to $\Gamma\cup\{\infty\}$, with $\infty$ a new top element. For empty support it is $\infty$. For nonempty support it is a chosen minimal element of $S$: no member of $S$ is strictly smaller than that choice. When $\Gamma$ is linearly ordered this is the least element. In a partial order “minimal” need not mean “least”.

## Sources

- Sonia L’Innocente and Vincenzo Mantova, [*Factorisation theorems for generalised power series*](https://arxiv.org/pdf/1710.07304v1), arXiv:1710.07304v1 (19 October 2017), §2.2, Definitions 2.2.1 and 2.2.3, p. 7, for the least exponent of a nonzero Hahn series over a field indexed by an ordered abelian group. Choice in a partial order and the value at zero belong to the pinned definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.orderTop](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Basic.lean#L254 "HahnSeries.orderTop").
