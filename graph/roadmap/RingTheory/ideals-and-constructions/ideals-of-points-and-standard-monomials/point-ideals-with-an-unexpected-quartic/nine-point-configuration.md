# The nine-point configuration admitting an unexpected quartic

Let $Z$ be a finite set of distinct points in $\mathbb P^2(\mathbb C)$. Write $I(Q)\subseteq\mathbb C[x,y,z]$ for the homogeneous ideal of a point $Q$ and $I(Z)=\bigcap_{Q\in Z} I(Q)$. For a homogeneous ideal $J$, write $J_4$ for its complex vector space of forms of degree four, including the zero form.

The set $Z$ admits an **unexpected quartic** if, for a general point $P$ of the plane, the following strict inequality holds:

$$
\dim_{\mathbb C}\!\left(\bigl(I(Z)\cap I(P)^3\bigr)_4\right)
  > \max\bigl\{\dim_{\mathbb C}\!\left(I(Z)_4\right)-6,\,0\bigr\}.
$$

Here general means that the condition holds on a nonempty Zariski-open subset of the plane. The intersection on the left imposes vanishing on $Z$ and multiplicity at least three at $P$. The expectation on the right starts with the **actual vector-space dimension** of the quartics through $Z$, before imposing the triple point.

This inequality holds for general $P$ **if and only if** a projective linear change of coordinates takes $Z$ to the following set, written in homogeneous coordinates:

$$
\begin{gathered}
\{\,[-1:0:1],\ [0:-1:1],\ [1:0:1],\ [0:1:1],\ [0:0:1],\\
 [1:-1:0],\ [1:1:0],\ [0:1:0],\ [1:0:0]\,\}.
\end{gathered}
$$

## Depends on

- [Projective Plane](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/nagata-curve-degree-bound/projective-plane.md), for the complex projective plane $\mathbb P^2(\mathbb C)$ containing $Z$ and $P$.
- [Point Ideal](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/nagata-curve-degree-bound/point-ideal.md), for the ideal $I(Q)$ of each point $Q$, and hence $I(Z)$ and $I(P)$.
- [Has Multiplicity At Least](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/nagata-curve-degree-bound/has-multiplicity-at-least.md), with $m=3$, for the triple-point condition $I(P)^3$ at $P$.
- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md) and [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md), for the homogeneous coordinates and the conditions imposed by $Z$.
- [Projectivity and projective linear group](../../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md), for equivalence of unordered point sets under $\mathrm{PGL}_3(\mathbb C)$.
- Definitions 1.1 and 1.3 of Farnik, Galuppi, Sodomaco and Trok (v3, pp. 1–2), for fat point ideals and the expected dimension relative to $I(Z)_4$.

## Proof depends on

- Proposition 2.2 (v3, p. 5), for the existence result in the coordinates of Example 1.5; Corollary 3.5 and Lemma 4.8 (pp. 9, 11), for the classification when the set has nine points.
- The proof of Theorem 1.6 (v3, pp. 11–12) uses Theorem 1.4 and the reducibility results cited there for smaller sets, and the incidences of the nine-point configuration for larger sets.

## Expansion

Formalize Theorem 1.6 with the general triple point distinct from the fixed points of $Z$, using the dimension criterion of Definition 1.3 and the coordinates in Proposition 2.2.

## Sources

- Łucja Farnik, Francesco Galuppi, Luca Sodomaco and William Trok, [*On the unique unexpected quartic in $\mathbb P^2$*](https://doi.org/10.1007/s10801-019-00922-6), *Journal of Algebraic Combinatorics* **53** (2021), no. 1, 131–146. Locators for [arXiv:1804.03590v3](https://arxiv.org/pdf/1804.03590v3): Definitions 1.1 and 1.3, pp. 1–2; Example 1.5 and Theorem 1.6, p. 3; coordinates in Proposition 2.2, p. 5; proof of Theorem 1.6, pp. 11–12. The authors credit Di Gennaro, Ilardi and Vallès for the example and recall the unexpected-curve framework of Cook II, Harbourne, Migliore and Nagel.
