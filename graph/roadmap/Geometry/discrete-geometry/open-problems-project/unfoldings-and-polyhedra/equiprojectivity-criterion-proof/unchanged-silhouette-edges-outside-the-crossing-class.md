# Silhouette edges outside the crossing class stay unchanged

Let $P\subset\mathbb R^3$ be a full-dimensional convex polytope. Fix a facet $f$ with outward unit normal $n_f$. Let $d$ be a unit direction parallel to the plane of $f$ and to no other facet plane except that of the opposite parallel facet, if it exists. For $t>0$ put

$$
u_\pm(t)=\frac{d\pm t n_f}{\sqrt{1+t^2}}.
$$

For an admissible view $u$, let $S_u$ be the set of edges of $P$ whose entire orthogonal projections along $u$ are sides of the projected polygon. There is a $\delta>0$ such that for every $0<t<\delta$ both views are admissible and every edge $e$ contained in neither $f$ nor its possible opposite parallel facet satisfies

$$
e\in S_{u_-(t)}\quad\Longleftrightarrow\quad e\in S_{u_+(t)}.
$$

If $f$ has no parallel counterpart, this covers every edge not contained in $f$.

## Depends on

- [Full-dimensional convex polytope](../../../part-01/platonic-solids-and-regular-polytopes/is-full-dim.md).
- [Face of a convex polytope](../../../part-01/platonic-solids-and-regular-polytopes/is-face.md): edges and facets are faces of [affine dimension](../../../part-01/platonic-solids-and-regular-polytopes/face-dim.md) one and two, respectively.
- [Equiprojective convex polyhedra with a given number of sides](../k-equiprojective-convex-polyhedra.md), for admissible views and sides of the orthogonal projection.

## Proof depends on

- [Orthogonal crossing of one parallel class of facet planes](orthogonal-crossing-of-one-facet-plane-class.md): neither facet incident to $e$ changes visibility.
- [Silhouette edges in an admissible view of a convex polyhedron](../silhouette-edges-of-convex-polyhedra.md): membership depends on whether those two facets have opposite visibility.

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective Polyhedra*](https://cccg.ca/proceedings/2003/33.pdf), CCCG 2003, §1, p. 47 (PDF p. 1), on when an edge can leave the shadow boundary; §3, pp. 48–49 (PDF pp. 2–3), opening paragraph and the normal perturbations following Lemma 3.1.
