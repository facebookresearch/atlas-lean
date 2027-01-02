# Tetrahedralizations of a point set using every point

A tetrahedralization of a finite point set in space divides its convex hull into tetrahedra that have their vertices in the set and meet face to face; here every point of the set must be a vertex of some tetrahedron.

**Definition.** Let $A\subset\mathbb R^3$ be a finite set whose convex hull $\operatorname{conv}(A)$ is three-dimensional. A *tetrahedralization of $A$ using every point* is a set $T$ of four-element subsets of $A$, its *cells*, such that

- each cell $\sigma\in T$ is affinely independent, so that $\operatorname{conv}(\sigma)$ is a nondegenerate tetrahedron;
- for all $\sigma,\sigma'\in T$, the intersection $\operatorname{conv}(\sigma)\cap\operatorname{conv}(\sigma')$ is a face of both $\operatorname{conv}(\sigma)$ and $\operatorname{conv}(\sigma')$, possibly empty;
- the tetrahedra cover the hull: $\bigcup_{\sigma\in T}\operatorname{conv}(\sigma)=\operatorname{conv}(A)$;
- every point of $A$ belongs to some cell of $T$, that is, is a vertex of one of the tetrahedra.

Without the last condition, $T$ is a triangulation of $A$ in the sense of Santos (Definition 1.1, with $d=3$, where an affinely spanning and affinely independent subset has exactly four points). Such a triangulation may leave points of $A$ unused, although it always uses the vertices of $\operatorname{conv}(A)$. Kaibel and Ziegler call a triangulation of a planar point set whose vertex set is the whole set *fine*.

## Depends on

- Affine independence, convex hulls, and the faces of a tetrahedron in $\mathbb R^3$.

## Proof depends on

None.

## Sources

- F. Santos, “Geometric bistellar flips: the setting, the context and a construction”, *Proceedings of the International Congress of Mathematicians, Madrid 2006*, Vol. III, European Mathematical Society (2007), 931–962, doi:[10.4171/022-3/46](https://doi.org/10.4171/022-3/46); [author version](https://arxiv.org/abs/math/0601746v1), §1.1, Definition 1.1 and the remark after it.
- V. Kaibel and G. M. Ziegler, “Counting lattice triangulations”, in *Surveys in Combinatorics 2003* (C. D. Wensley, ed.), Cambridge University Press (2003), 277–308, doi:[10.1017/CBO9781107359970.009](https://doi.org/10.1017/CBO9781107359970.009); [arXiv:math/0211268v2](https://arxiv.org/abs/math/0211268v2), §2: fine triangulations of a planar point set, whose vertex set is the whole set.
