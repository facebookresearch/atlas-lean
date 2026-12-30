# Addition along a summation filter

Let $M$ be a commutative additive monoid with a topology for which addition is continuous.
Let $I$ be any index set, $L$ a filter on its finite subsets, $f,g:I\to M$ two families
and $a,b\in M$. Suppose that as the finite subset $S$ varies along $L$,

$$
\sum_{i\in S} f(i)\longrightarrow a
\qquad\text{and}\qquad
\sum_{i\in S} g(i)\longrightarrow b.
$$

Then along the same filter,

$$
\sum_{i\in S}\bigl(f(i)+g(i)\bigr)\longrightarrow a+b.
$$

No separation axiom is assumed. The improper filter is allowed; along it every limit condition holds.

## Sources

- The mathlib Community, *mathlib4*, [`HasSum.add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean#L311-L318), the additive form of `HasProd.mul`.
