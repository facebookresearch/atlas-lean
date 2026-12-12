# Normalized objective gap between polytope vertices

Let $P$ be a polytope and $x$ a linear objective on its ambient real vector space. Let vertices $v_-$ and $v_+$ attain the minimum and maximum of $x$ over $P$, respectively, with $x(v_+) > x(v_-)$. Put $\Delta_x=x(v_+)-x(v_-)$. The **normalized objective gap** between vertices $u$ and $v$ is

$$
\frac{\lvert x(u)-x(v)\rvert}{\Delta_x}.
$$

## Depends on

- [Simplex algorithm and the polytope model](../../../convex-geometry/linear-and-integer-optimization/linear-programming/simplex-algorithm.md), for a linear objective on a feasible polytope.

## Proof depends on

None. This is a definition on a polytope with a specified objective of positive range.

## Expansion

The normalization uses the range over the whole polytope, not the range over the two input vertices. Keep the extremal values and positivity separate from any [face-move graph](face-move-graph.md) distance condition. Theorem 1.1 of the cited preprint uses this fraction to select pairs; the definition itself asserts no lower bound on their distances.

## Sources

- OpenAI, [fixed specification of `Objective` and `Objective.gap`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Polytope.lean#L66-L74), in `lean/OAI/Geometry/Hirsch/Polytope.lean`.
- OpenAI, [*Superpolynomial graph diameter of simple polytopes*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf), preprint, November 24, 2026, §1, Theorem 1.1 (positive objective range and relative objective difference).
