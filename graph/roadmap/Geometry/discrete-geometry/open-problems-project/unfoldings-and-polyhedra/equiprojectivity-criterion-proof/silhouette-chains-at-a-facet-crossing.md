# Silhouette chains on opposite sides of a facet crossing

Let $P\subset\mathbb R^3$ be a full-dimensional convex polytope. Fix a facet $f$ and let $f'$ denote its opposite parallel facet, if one exists. Let $d$ be a unit vector parallel to the plane of $f$ and to no facet plane outside this parallel class. For $t>0$ take the two views

$$
u_-(t)=\frac{d-t n_f}{\sqrt{1+t^2}},\qquad
u_+(t)=\frac{d+t n_f}{\sqrt{1+t^2}},
$$

where $n_h$ is the outward unit normal of a facet $h$. In an admissible view $u$, a facet $h$ is visible when $u\cdot n_h>0$ and invisible when $u\cdot n_h<0$. Write $S_u(h)$ for the set of edges of $P$ contained in $h$ whose orthogonal projections along $u$ are sides of the projected polygon.

For each facet $h$ in the crossing class, use $d$ in the plane of $h$ to split its boundary into two chains. The upper chain $U_d(h)$ consists of the edges visible from $d$ in that plane: at the supporting line of the edge, $d$ points into the open half-plane exterior to $h$. The lower chain $L_d(h)$ consists of the remaining edges of $h$.

There is a $\delta>0$ such that for every $0<t<\delta$ both views are admissible and the following statements hold. The facet $f$ is invisible from $u_-(t)$ and visible from $u_+(t)$, with

$$
S_{u_-(t)}(f)=U_d(f),\qquad S_{u_+(t)}(f)=L_d(f).
$$

If $f'$ exists, it is visible from $u_-(t)$ and invisible from $u_+(t)$, with

$$
S_{u_-(t)}(f')=L_d(f'),\qquad S_{u_+(t)}(f')=U_d(f').
$$

## Depends on

- [Full-dimensional convex polytope](../../../part-01/platonic-solids-and-regular-polytopes/is-full-dim.md).
- [Face of a convex polytope](../../../part-01/platonic-solids-and-regular-polytopes/is-face.md): edges and facets are faces of [affine dimension](../../../part-01/platonic-solids-and-regular-polytopes/face-dim.md) one and two, respectively.
- [Equiprojective convex polyhedra with a given number of sides](../k-equiprojective-convex-polyhedra.md), for admissibility, orthogonal projection and the sides of the image.

## Proof depends on

- [Orthogonal crossing of one parallel class of facet planes](orthogonal-crossing-of-one-facet-plane-class.md), for the signs of the facet normals against the two views.
- [Silhouette edges in an admissible view of a convex polyhedron](../silhouette-edges-of-convex-polyhedra.md), for the test using the two incident facets of an edge.
- At an edge of $f$, the outward normal of the other incident facet, projected into the plane of $f$, points outward perpendicular to that edge.

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective Polyhedra*](https://cccg.ca/proceedings/2003/33.pdf), CCCG 2003, §3, p. 49 (PDF p. 3), the definitions before Lemma 3.2, Figure 3, Lemma 3.2 and Corollary 3.1. With the outward normal convention here, their perturbation vector is $\varepsilon=-t n_f$, so their $d+\varepsilon$ gives the view $u_-(t)$.
