# Asymptotic $\Theta(n^2 / \log n)$ diameter of the $n \times n \times n$ Rubik's cube

For the $n \times n \times n$ Rubik's cube ($n \ge 2$) under single-slice $90^\circ$ turns, the diameter of the graph of reachable color configurations scales as $\Theta(n^2 / \log n)$.

For each integer $n \ge 2$, model the $n \times n \times n$ Rubik's cube as the set of $n^3$ cubies at coordinates $(x, y, z) \in \{0, \dots, n - 1\}^3$ whose $6n^2$ exterior facelets carry six distinct colors (one uniform color per face in the solved configuration). A *legal move* rotates one of the $3n$ single slices (all cubies sharing a fixed coordinate $x$, $y$, or $z$) by $\pm 90^\circ$ around its perpendicular axis. Let $\Gamma_n$ be the connected undirected configuration graph whose vertices are all colorings of the $6n^2$ exterior facelets reachable from the solved state, with an edge between configurations differing by a single legal move.

Then there exist absolute constants $0 < c_1 \le c_2$ such that for every integer $n \ge 2$,

$$c_1 \frac{n^2}{\log n} \le \mathrm{diam}(\Gamma_n) \le c_2 \frac{n^2}{\log n}.$$

## Depends on

None.

## Proof depends on

None.

## Expansion

Decompose the Demaine–Demaine–Eisenstat–Lubiw–Winslow proof into: (1) partitioning the $6n^2$ exterior facelets into $\Theta(n^2)$ independent $24$-cubie clusters (orbits under slice turns) and counting reachable color configurations ($\log |V(\Gamma_n)| = \Theta(n^2)$), (2) counting lower bound $\mathrm{diam}(\Gamma_n) \ge \Omega(n^2 / \log n)$ from the $6n$-move branching factor, and (3) parallelized commutator batching solving $O(\log n)$ clusters simultaneously to achieve an $O(n^2 / \log n)$ upper bound.

## Sources

- E. D. Demaine, M. L. Demaine, S. Eisenstat, A. Lubiw, and A. Winslow, *Algorithms for solving Rubik's cubes*, in: *Algorithms — ESA 2011*, Lecture Notes in Computer Science 6942, Springer (2011), 689–700, Section 2 and Section 4, [DOI: 10.1007/978-3-642-23719-5_58](https://doi.org/10.1007/978-3-642-23719-5_58).
