# Graph-distance circuit barriers for offset Euclidean annuli

Let $\delta>0$ and draw the triangular lattice
$\delta(\mathbb Z+e^{i\pi/3}\mathbb Z)$ in the complex plane with straight
edges between sites at distance $\delta$. Write $d$ for graph distance,
measured in edges. For any center $w\in\mathbb C$, choose a site $z$
with $|z-w|\le\delta$. The center need not be a lattice site.

Let $0<r<R$ and let $n\ge1$ be an integer such that

$$
r\ge10\delta,\qquad 4r\le n\delta,\qquad 4n\delta\le R.
$$

Suppose a simple lattice cycle has every vertex $v$ in the band
$n\le d(z,v)\le3n$, and $z$ lies in a bounded connected component of
the complement of its polygon. Then every finite nearest-neighbor site
path with a vertex at distance at most $r+\delta$ from $w$ and a vertex
at distance at least $R-\delta$ from $w$ shares a vertex with the cycle.

In particular, this holds for a path whose polygonal drawing joins the
two circles of radii $r$ and $R$ about $w$, even if it meets a circle in
the interior of an edge.

## Depends on

- [Sites of the triangular lattice at mesh $\delta$](critical-site-percolation-and-exploration/site-point.md)
- [Adjacent sites and their dual faces](critical-site-percolation-and-exploration/face-adjacent.md)
- [Connected sets](../../../Topology/general-topology/connectedness/connected-sets/connected-sets.md)

## Proof depends on

- [Triangle inequality for distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md)
- [A preconnected set meets the frontier of every set it crosses](../../../Topology/general-topology/connectedness/inter-frontier-nonempty-of-inter-compl.md)

## Expansion

The geometric comparison involves both the offset of the center and the
length of a lattice edge. The separation conclusion concerns a common
site, not just an intersection of polygonal drawings.

## Sources

- The offset and boundary margins are derived here. For the annular
  crossing estimate, see N. Sun,
  [*Conformally invariant scaling limits in planar critical percolation*](https://doi.org/10.1214/11-PS180),
  *Probability Surveys* 8 (2011), 155–209, §3.2, Theorem 3.7, p. 173 (not read; unverified).
