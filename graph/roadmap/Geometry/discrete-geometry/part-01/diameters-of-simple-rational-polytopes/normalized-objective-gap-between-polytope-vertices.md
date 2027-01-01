# Normalized objective gap between polytope vertices

Let $P$ be a polytope in a finite-dimensional real vector space, that is, the convex hull of finitely many points; neither rationality nor simplicity is assumed. Let $x$ be a linear objective on this space. Let vertices $v_-$ and $v_+$ attain the minimum and maximum of $x$ over $P$, respectively, with $x(v_+) > x(v_-)$. Put $\Delta_x=x(v_+)-x(v_-)$. The **normalized objective gap** between vertices $u$ and $v$ is

$$
\frac{\lvert x(u)-x(v)\rvert}{\Delta_x}.
$$

It lies between $0$ and $1$, and the gap between $v_-$ and $v_+$ is $1$.

## Depends on

- [Simplex algorithm and the polytope model](../../../convex-geometry/linear-and-integer-optimization/linear-programming/simplex-algorithm.md), for a linear objective on a feasible polytope.

## Proof depends on

None. This is a definition on a polytope with a specified objective of positive range.

## Expansion

The normalization uses the range over the whole polytope, not the range over the two input vertices. Keep the extremal values and positivity separate from any [face-move graph](face-move-graph.md) distance condition. The statement on [superpolynomial distances with face moves](superpolynomial-distance-with-face-moves.md) uses this fraction to select pairs; the definition itself asserts no lower bound on their distances.

The same normalization is used for approximate solutions of optimization problems. The *differential ratio* of a solution is the difference between its value and the worst value, divided by the difference between the optimal and the worst value. If $x$ is maximized over $P$, the differential ratio of a vertex $v$ is $(x(v)-x(v_-))/\Delta_x$. The gap between $u$ and $v$ is therefore the absolute difference of their differential ratios, and the gap between $v$ and $v_+$ is $1$ minus the ratio of $v$.

## Sources

- J. Monnot, "Differential approximation of NP-hard problems with equal size feasible solutions", *RAIRO Operations Research* 36 (2002), 279–297, <https://doi.org/10.1051/ro:2003008>, Definition 1.2 (p. 282), the differential ratio. The gap between two vertices is derived here from that definition. Read in the open-access copy <https://www.numdam.org/item/RO_2002__36_4_279_0/>.
- OpenAI, "Superpolynomial graph diameter of simple polytopes" (preprint, 2026; not read; unverified), for the use of the gap to select pairs of vertices.
