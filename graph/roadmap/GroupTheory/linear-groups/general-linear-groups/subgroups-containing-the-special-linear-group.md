# Subgroups of the general linear group that contain the special linear group

Let $R$ be a commutative ring with identity, let $R^\times$ be its group of units, and let $n\ge1$. The assignments

$$
H\longmapsto\det(H)=\{\det h:h\in H\},\qquad
D\longmapsto\{g\in\mathrm{GL}_n(R):\det g\in D\}
$$

are mutually inverse bijections between the subgroups $H$ of $\mathrm{GL}_n(R)$ that contain $\mathrm{SL}_n(R)$ and the subgroups $D$ of $R^\times$. Both preserve inclusions.

In particular, a subgroup $H$ of $\mathrm{GL}_n(R)$ that contains $\mathrm{SL}_n(R)$ is all of $\mathrm{GL}_n(R)$ if and only if every unit of $R$ is the determinant of an element of $H$.

## Depends on

- [Special linear group over a commutative ring](../../../Geometry/geometric-group-theory/ping-pong-and-free-subgroups/special-linear-group.md)
- [Inverse of a square matrix](../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md), for invertible matrices and units
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [The determinant of a composition](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/det-comp.md), for $\det(gh)=\det(g)\det(h)$

## Expansion

Compare the statement with a published account of the subgroups between $\mathrm{SL}_n(R)$ and $\mathrm{GL}_n(R)$, and cite it with an exact locator.

## Related topics

- [Correspondence theorem for groups](../../group-basics/homomorphisms-and-isomorphism-theorems/correspondence-theorem.md), of which this is the case of the determinant

## Sources

- David S. Dummit and Richard M. Foote, Abstract Algebra, 3rd ed., John Wiley & Sons, 2004, §3.3, Theorem 20, p. 99, for the correspondence between the subgroups that contain a normal subgroup and the subgroups of the quotient.
- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 1, Theorem 1.47 and Corollary 1.48, as cited on the page on the correspondence theorem: background, for the same correspondence.
- The statement in this form and its proof are derived here.
