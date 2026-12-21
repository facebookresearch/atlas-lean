# Squaring the circle is impossible

Let $U=\{(0,0),(1,0)\}\subset\mathbb R^2$. Then

$$
(\sqrt{\pi},0)\notin C(U),
$$

where $C(U)$ is the [straightedge-and-compass closure](../straightedge-and-compass-constructions/straightedge-and-compass-closure.md). Consequently, from a unit circle with its center and a marked radius, an unmarked straightedge and compass cannot construct a square having exactly the same area as the circle.

Indeed, the circle has area $\pi$, so such a square would have side length $\sqrt\pi$. A construction of an arbitrarily oriented square would also construct its side length on the initial axis. The assertion concerns exact finite constructions, not approximation of the area.

## Proof sketch

Every constructible real number is algebraic over $\mathbb Q$. Hermite–Lindemann, applied to $i\pi$ and $e^{i\pi}=-1$, shows that $\pi$ is transcendental. If $\sqrt\pi$ were algebraic, its square would be algebraic too, a contradiction.

## Depends on

- [Straightedge-and-compass point constructions](../straightedge-and-compass-constructions/straightedge-and-compass-closure.md).

## Proof depends on

- [Coordinates of constructible points](../straightedge-and-compass-constructions/coordinates-of-constructible-points.md).
- [Algebraicity and degree of a constructible real number](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/gauss-wantzel-theorem-on-constructible-polygons/constructible-degree-pow-two.md), using its algebraicity conclusion.
- [Hermite–Lindemann theorem](../../../../NumberTheory/diophantine-approximation/transcendence-irrationality/hermite-lindemann.md).

## Sources

- Thomas W. Judson, [*Abstract Algebra: Theory and Applications, Remixed!*](https://openmathbooks.org/aatar/section-constructions-conc.html), remixed by Oscar Levin, Annual Remixed Edition 2020, §8.7.1 “Doubling the Cube and Squaring the Circle”, paragraph “Squaring the circle”.
- Joseph Lipman, [*Notes and Exercises on Constructibility*](https://www.math.purdue.edu/~jlipman/553-F09/constructibility-notes.pdf), Purdue MA 553, Fall 2009, p. 2, Theorem 2 and its corollary.
