# Doubling the cube is impossible

Let $U=\{(0,0),(1,0)\}\subset\mathbb R^2$, and let $\alpha>0$ be the real solution of $\alpha^3=2$. Then

$$
(\alpha,0)\notin C(U),
$$

where $C(U)$ is the [straightedge-and-compass closure](../straightedge-and-compass-constructions/straightedge-and-compass-closure.md). Thus, starting from a unit segment, a straightedge and compass cannot construct the edge of a cube of volume $2$. Rescaling gives the corresponding impossibility of doubling the volume of any given cube when its edge is the unit of length.

This concerns exact finite constructions with an unmarked straightedge and compass, not marked-ruler constructions or approximations.

## Proof sketch

The minimal polynomial of $\alpha$ over $\mathbb Q$ is $X^3-2$, irreducible by Eisenstein at $2$, so $[\mathbb Q(\alpha):\mathbb Q]=3$. The degree theorem for constructible numbers excludes $3$. This uses only the necessary degree condition; a power-of-two degree by itself is not asserted to be sufficient for constructibility.

## Depends on

- [Straightedge-and-compass point constructions](../straightedge-and-compass-constructions/straightedge-and-compass-closure.md).

## Proof depends on

- [Coordinates of constructible points](../straightedge-and-compass-constructions/coordinates-of-constructible-points.md).
- [Algebraicity and degree of a constructible real number](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/gauss-wantzel-theorem-on-constructible-polygons/constructible-degree-pow-two.md).

## Sources

- Thomas W. Judson, [*Abstract Algebra: Theory and Applications, Remixed!*](https://openmathbooks.org/aatar/section-constructions-conc.html), remixed by Oscar Levin, Annual Remixed Edition 2020, §8.7.1 “Doubling the Cube and Squaring the Circle”, paragraph “Doubling the cube is impossible”.
- Joseph Lipman, [*Notes and Exercises on Constructibility*](https://www.math.purdue.edu/~jlipman/553-F09/constructibility-notes.pdf), Purdue MA 553, Fall 2009, p. 2, Theorem 2 and its degree corollary.
