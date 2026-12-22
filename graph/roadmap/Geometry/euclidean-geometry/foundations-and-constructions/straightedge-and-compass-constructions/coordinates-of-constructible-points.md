# Coordinates of constructible points

Let $U=\{(0,0),(1,0)\}\subset\mathbb R^2$, and let $C(U)$ be its [straightedge-and-compass closure](straightedge-and-compass-closure.md). Let $K\subseteq\mathbb R$ be the field of [constructible real numbers](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/gauss-wantzel-theorem-on-constructible-polygons/is-constructible.md): the smallest subfield containing $\mathbb Q$ and closed under square roots of its nonnegative elements.

For every $x,y\in\mathbb R$,

$$
(x,y)\in C(U)\quad\Longleftrightarrow\quad x\in K\ \text{and}\ y\in K.
$$

The construction uses finitely many exact operations, not limits or numerical approximations. This result identifies the geometric point model with the algebraic field; it does not define a second field of constructible numbers.

## Proof sketch

In coordinates, line-line intersections solve linear equations, line-circle intersections solve quadratic equations, and subtracting two distinct circle equations reduces circle-circle intersections to the line-circle case. Conversely, similar triangles and the geometric-mean construction realize the field operations and nonnegative square roots. Induction over finite construction steps gives $C(U)\subseteq K^2$. Conversely, induction over finite expressions in field operations and nonnegative square roots constructs each coordinate and then their Cartesian pair.

## Depends on

- [Straightedge-and-compass point constructions](straightedge-and-compass-closure.md).
- [Constructible real numbers](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/gauss-wantzel-theorem-on-constructible-polygons/is-constructible.md).

## Proof depends on

None beyond the statement prerequisites.

## Sources

- Anton Petrunin, [*Euclidean plane and its relatives: a minimalist introduction*](https://arxiv.org/abs/1302.1630v25), arXiv v25, July 7, 2025, Chapter 19 §C, Theorem 19.8, for the coordinate characterization with initial points $(0,0)$ and $(1,0)$ and circles specified by center and point.
- Arseniy Akopyan and Roman Fedorov, [*Two circles and only a straightedge*](https://arxiv.org/abs/1709.02562v2), arXiv v2, December 25, 2017, §2 and Remark 5(iv), for why freely chosen auxiliary points add no power when both instruments and two distinct points are available.
- Thomas W. Judson, [*Abstract Algebra: Theory and Applications, Remixed!*](https://openmathbooks.org/aatar/section-constructions.html), remixed by Oscar Levin, Annual Remixed Edition 2020, §8.1.3, Theorem 8.1, Lemma 8.3, Lemmas 8.5–8.6 and Theorem 8.7, for field operations, square roots and intersection equations.
