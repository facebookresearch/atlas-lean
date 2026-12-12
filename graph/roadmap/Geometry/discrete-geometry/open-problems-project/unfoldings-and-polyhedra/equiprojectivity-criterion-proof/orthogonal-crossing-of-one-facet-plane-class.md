# Orthogonal crossing of one parallel class of facet planes

Let $P\subset\mathbb R^3$ be a full-dimensional convex polytope with its finite set of facets, and write $n_G$ for the outward unit normal to a facet $G$. Fix a facet $F$ and a direction $d\in S^2$ with $d\cdot n_F=0$. Suppose $d\cdot n_G\ne0$ for every facet $G$ whose plane is not parallel to the plane of $F$. The parallel class of $F$ consists of $F$ and at most one opposite facet, whose outward normal is $-n_F$.

The local direction path

$$
\gamma(t)=\frac{d+t n_F}{\sqrt{1+t^2}}
$$

lies on the unit sphere, has $\gamma(0)=d$ and $\gamma'(0)=n_F$, and crosses the great circle $S^2\cap n_F^\perp$ orthogonally at $t=0$. There is a common $\delta>0$ such that for $0<|t|<\delta$, $\gamma(t)$ is admissible. On this interval, $\gamma(t)\cdot n_F$ has the sign of $t$, the corresponding dot product for an opposite parallel facet has the reverse sign, and $\gamma(t)\cdot n_G$ has the same sign as $d\cdot n_G$ for every facet $G$ not parallel to $F$.

## Depends on

- [Equiprojective convex polyhedra with a given number of sides](../k-equiprojective-convex-polyhedra.md): an admissible direction is a unit vector parallel to no facet plane.
- [Great circle set](../../../../differential-geometry/differentiable-manifolds/riemannian-geometry/geodesics-of-the-round-sphere/great-circle-set.md): a facet-direction circle is a plane through the origin intersected with the unit sphere.

## Proof depends on

- [Great circles through a point with a given velocity](../../../../differential-geometry/differentiable-manifolds/riemannian-geometry/geodesics-of-the-round-sphere/great-circle-curve-spec.md): the unit-speed normal arc through $d$ with initial tangent $n_F$.

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective Polyhedra*](https://cccg.ca/proceedings/2003/33.pdf), CCCG 2003, pp. 47–50, §3, Lemma 3.1 and the paragraph following it on p. 49, including Figure 3(a): orthogonal crossing, the possible parallel counterpart, and the two small normal perturbations $d\pm\varepsilon$ affecting no other facets. The displayed path gives unit representatives of these directions using the outward normal as its positive direction.
