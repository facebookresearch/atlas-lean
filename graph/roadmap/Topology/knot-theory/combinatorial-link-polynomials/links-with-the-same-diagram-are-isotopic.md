# Links with the same oriented diagram are ambient isotopic

Let $L=(\gamma_0,\ldots,\gamma_{n-1})$ and $L'=(\gamma'_0,\ldots,\gamma'_{n-1})$ be [parametrized links](../knots-links-and-ambient-isotopy/parametrized-link.md) in $\mathbb R^3$ with the same number $n$ of components, whose standard projections $\pi(x,y,z)=(x,y)$ are [regular](../knot-diagrams/is-regular-projection.md). Write $z_i(t)$ for the [height](../knot-diagrams/height-at.md) of $\gamma_i(t)$. Suppose that they have the same oriented diagram in the following sense.

1. For each $i<n$ there is an [orientation-preserving reparametrization of the circle](../knots-links-and-ambient-isotopy/circle-reparam.md) with lift $f_i$ such that $\pi\circ\gamma'_i\circ f_i=\pi\circ\gamma_i$. Write $z'_i(t)$ for the height of $\gamma'_i(f_i(t))$.
2. At every crossing the same strand is over: whenever $(i,t)$ and $(j,u)$ are distinct parameter points of $L$ with $\pi\gamma_i(t)=\pi\gamma_j(u)$, one has $z_i(t)>z_j(u)$ if and only if $z'_i(t)>z'_j(u)$.

Then $L$ and $L'$ are [isotopic as oriented labeled links](../knots-links-and-ambient-isotopy/isotopic-2.md): there is a smooth ambient isotopy $(H_t)$ of $\mathbb R^3$ with $H_1\circ\gamma_i=\gamma'_i\circ f_i$ for every $i<n$. For $n=0$ both links are empty and the identity isotopy serves.

## Depends on

- [Parametrized link](../knots-links-and-ambient-isotopy/parametrized-link.md)
- [Regular projections](../knot-diagrams/is-regular-projection.md)
- [Height of a parameter point](../knot-diagrams/height-at.md)
- [Orientation-preserving reparametrization of the circle](../knots-links-and-ambient-isotopy/circle-reparam.md)
- [Isotopy of parametrized links](../knots-links-and-ambient-isotopy/isotopic-2.md)

## Proof depends on

- [Smooth ambient isotopy of $\mathbb R^3$](../knots-links-and-ambient-isotopy/ambient-isotopy-2.md)
- [Smooth embeddings](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md), for the injective immersions of the compact union of $n$ circles
- [Homeomorphisms from a compact space to a Hausdorff space](../../compactness/maps-from-compact-to-hausdorff/homeomorphism-criterion.md), for the continuous bijection from the compact union of circles onto its image
- [A cutoff that rises from zero to one](../../../Analysis/calculus-in-normed-spaces/smooth-maps/smooth-transition-functions/a-cutoff-that-rises-from-zero-to-one.md), for the extension of the isotopy to all real times
- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md), for the smoothness of the inverse family

The proof also uses the isotopy extension theorem for a compact submanifold of a manifold without boundary: M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976, Chapter 8, §1, Theorem 1.3.

## Expansion

The statement and its proof are derived here. A good expansion gives the isotopy extension theorem a page of its own.

## Sources

- G. Burde, H. Zieschang, and M. Heusener, *Knots*, 3rd ed., De Gruyter Studies in Mathematics 5 (2014), Chapter 1, [doi:10.1515/9783110270785](https://doi.org/10.1515/9783110270785), for the setting of link diagrams.
- The statement in this form and its proof are derived here.
