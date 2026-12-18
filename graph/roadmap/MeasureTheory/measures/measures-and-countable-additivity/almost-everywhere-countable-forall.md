# Almost everywhere for a countable family of predicates

Let $X$ be a set and let $\mu$ assign a value in $[0,\infty]$ to each subset of $X$. Assume that $\mu$ is monotone, vanishes on the empty set and is countably subadditive on pairwise disjoint sequences. Say a predicate holds almost everywhere if its failure set has $\mu$-value zero.

For any countable index set $I$ and predicates $P_i$ on $X$, the following are equivalent:

- For almost every $x$, $P_i(x)$ holds for every $i\in I$.
- For every $i\in I$, $P_i(x)$ holds for almost every $x$.

No measurability assumption on the predicates is required.

## Sources

- Mathlib, [`MeasureTheory.ae_all_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/OuterMeasure/AE.lean#L151-L153).
