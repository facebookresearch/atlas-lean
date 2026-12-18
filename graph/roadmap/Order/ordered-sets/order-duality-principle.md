# Duality principle for partially ordered sets

Let $(P, \le)$ be a partially ordered set, and let $\ge$ be the reverse relation, with $x \ge y$ iff $y \le x$.

1. $(P, \ge)$ is a partially ordered set, the *dual* $P^\partial$ of $P$.
2. For every subset $S \subseteq P$ and every $a \in P$:
   - $a$ is the supremum of $S$ in $P^\partial$ iff $a$ is the infimum of $S$ in $P$;
   - $a$ is the infimum of $S$ in $P^\partial$ iff $a$ is the supremum of $S$ in $P$.
3. Let $\Phi$ be a statement about partially ordered sets expressed in terms of the order relation $\le$. Concepts defined from $\le$ are allowed, such as upper and lower bounds, suprema and infima. Let $\Phi^\partial$ be the *dual statement*, obtained by replacing $\le$ with $\ge$ throughout. In $\Phi^\partial$, suprema and infima are interchanged, and so are upper and lower bounds. If $\Phi$ holds in every partially ordered set, then $\Phi^\partial$ holds in every partially ordered set.

## Proof sketch

Reflexivity, antisymmetry and transitivity of $\ge$ follow at once from those of $\le$, so $P^\partial$ is a partially ordered set. An upper bound of $S$ in $P^\partial$ is exactly a lower bound of $S$ in $P$. A least element of a set in $P^\partial$ is exactly a greatest element of that set in $P$. Hence suprema in $P^\partial$ are infima in $P$, and symmetrically. For the last part, $\Phi^\partial$ holds in $P$ exactly when $\Phi$ holds in $P^\partial$. The latter is true because $P^\partial$ is a partially ordered set and $\Phi$ holds in all of them.

## Depends on

- [Dual of a partially ordered set](dual-partial-order.md)
- [Partially ordered set](partial-order.md)
- [Least upper bound of a subset](supremum.md)

## Proof depends on

- [Lower bound of a subset of a partially ordered set: an element below every element of the subset](lower-bound.md)
- [Upper bound of a subset](upper-bound.md)
- [Greatest element of a subset S of a partially ordered set: an element m of S with s ≤ m for every s in S](greatest-element.md)
- [Least element of a subset S of a partially ordered set: an element m of S with m ≤ s for every s in S](least-element.md)

## Sources

- B. A. Davey and H. A. Priestley, Introduction to Lattices and Order, 2nd edition, Cambridge University Press, 2002.
