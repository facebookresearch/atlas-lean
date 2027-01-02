# Asymptotic $\Theta(n^2 / \log n)$ diameter of the $n \times n \times n$ Rubik's cube

For the $n \times n \times n$ Rubik's cube ($n \ge 2$) under single-slice $90^\circ$ turns, the diameter of the graph of reachable color configurations scales as $\Theta(n^2 / \log n)$.

For each integer $n \ge 2$, model the $n \times n \times n$ Rubik's cube as the set of $n^3$ cubies at coordinates $(x, y, z) \in \{0, \dots, n - 1\}^3$ whose $6n^2$ exterior facelets carry six distinct colors (one uniform color per face in the solved configuration). A *legal move* rotates one of the $3n$ single slices (all cubies sharing a fixed coordinate $x$, $y$, or $z$) by $\pm 90^\circ$ around its perpendicular axis. Let $\Gamma_n$ be the connected undirected configuration graph whose vertices are all colorings of the $6n^2$ exterior facelets reachable from the solved state, with an edge between configurations differing by a single legal move.

Then there exist absolute constants $0 < c_1 \le c_2$ such that for every integer $n \ge 2$,

$$c_1 \frac{n^2}{\log n} \le \mathrm{diam}(\Gamma_n) \le c_2 \frac{n^2}{\log n}.$$

## Depends on


- [Quarter-turn model of the generalized Rubik’s cube](rubiks-cube-quarter-turn-model.md)

## Proof depends on


- [Exponential count of reachable Rubik’s cube colorings](rubiks-cube-reachable-color-count.md)

## Expansion

Describe the full partition of exterior cubie positions into slice-turn orbits and justify that there are $\Theta(n^2)$ such orbits. Explain how the facelets inherit this partition, including the edge and corner cases and the cross and center cases for odd $n$. Use 24 as an upper bound on orbit size rather than a common size, and distinguish orbit invariance from independent recoloring, which the reachable-coloring count only needs on the specified interior family.

Deduce the diameter lower bound from the reachable-coloring count. There are $6n$ possible turns, so at most $\sum_{j=0}^k(6n)^j$ colorings lie within $k$ moves of the fixed solved coloring. Compare this with the count to show that some reachable coloring is at distance $\Omega(n^2/\log n)$ from the solved coloring and hence that the diameter has the same lower bound.

For the upper bound, justify parity correction and the treatment of exceptional clusters before batching. Derive the parallel commutator construction for clusters in a common configuration whose coordinates lie in a product $X\times Y$ of two sets of slice indices, including why it leaves every cluster outside this product and the two diagonal blocks $X\times X$ and $Y\times Y$ unchanged. Clusters in the diagonal blocks can be disturbed. Account for grouping by configuration patterns in blocks of logarithmic size and solving clusters in diagonal blocks separately. If the construction solves relative to the centers, account for restoring the fixed solved orientation as well. Combine these costs to obtain the $O(n^2/\log n)$ move bound.

## Sources

- E. D. Demaine, M. L. Demaine, S. Eisenstat, A. Lubiw, and A. Winslow, *Algorithms for solving Rubik's cubes*, in: *Algorithms — ESA 2011*, Lecture Notes in Computer Science 6942, Springer (2011), 689–700, Section 2 and Section 4, [DOI: 10.1007/978-3-642-23719-5_58](https://doi.org/10.1007/978-3-642-23719-5_58).
