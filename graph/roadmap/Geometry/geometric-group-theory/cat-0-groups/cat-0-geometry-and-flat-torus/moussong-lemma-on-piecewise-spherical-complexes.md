# Moussong's lemma on piecewise spherical complexes with long edges

A metric space, in which the distance $\infty$ is allowed, is a *$\mathrm{CAT}(1)$ space* if any two points at a distance less than $\pi$ are joined by a geodesic, and every geodesic triangle of perimeter less than $2\pi$ satisfies the comparison inequality with the unit sphere $S^2$: the distance of two points of the triangle is at most the distance of the corresponding points of the triangle in $S^2$ with the same side lengths.

Let $L$ be a finite simplicial complex in which every simplex has the metric of a spherical simplex, spanned by linearly independent unit vectors at its vertices (the set of the unit vectors in their nonnegative span), such that every face has the induced metric. The distance in $L$ is the infimum of the lengths of the paths that consist of finitely many great circle arcs, each in a simplex, and $\infty$ if there is no such path. Suppose that all edges of $L$ have a length of at least $\pi/2$.

**Lemma (Moussong).** $L$ is a $\mathrm{CAT}(1)$ space if and only if it satisfies the *metric flag condition*: every nonempty set $T$ of vertices that are pairwise joined by edges, and for which the matrix $(\cos d_{st})_{s,t\in T}$ is positive definite, spans a simplex of $L$. Here $d_{st}$ is the length of the edge between $s\ne t$, and $d_{ss}=0$.

## Depends on

None.

## Proof depends on

None yet; see the Expansion.

## Expansion

If all edges have the length $\pi/2$, the matrix is the identity matrix, and the condition says that $L$ is a flag complex; this case is Gromov's lemma and can have a page of its own. A good expansion of the general case follows the proof in the book cited below.

## Related topics

- [Metric cube complexes and Gromov's link condition](../cube-complexes/metric-cube-complex-and-gromov-link-condition.md), whose proof outline uses the case of edges of length $\pi/2$

## Sources

- Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, [DOI 10.1515/9781400845941](https://doi.org/10.1515/9781400845941), Lemma I.7.4 (not read; unverified).
- Gabor Moussong, *Hyperbolic Coxeter Groups*, Ph.D. thesis, The Ohio State University, 1988 (not read; unverified), to which the lemma is credited.
