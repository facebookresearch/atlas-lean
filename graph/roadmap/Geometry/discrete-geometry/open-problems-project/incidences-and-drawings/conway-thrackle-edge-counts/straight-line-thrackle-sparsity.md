# Edge bound for straight-line thrackles

Let $G=(V,E)$ be a finite simple graph drawn in the Euclidean plane. The vertices are distinct points, and each edge is the closed segment between its endpoints and contains no other vertex. Suppose incident edges meet only at their common endpoint, and nonincident edges meet once at a proper crossing in the interiors of both segments. Then $|E|\le |V|$. There is no restriction to vertices in convex position or to vertices with no three collinear.

## Depends on

- [Closed segment in the plane](../../../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/segment.md).

## Proof depends on

- [Proper segment crossings persist under small endpoint perturbations](proper-segment-crossing-persists.md).
- [Leftmost choices cover the edges of a straight-line thrackle in general position](leftmost-edges-cover-thrackle.md).

## Remarks

The statement uses straight segments, not the general arcs of a [topological thrackle drawing](../topological-thrackle-drawing.md). It requires the stated meeting rule, not just [odd intersection parity](../generalized-plane-thrackle-drawing.md).

## Sources

- J. Pach and E. Sterling, [*Conway’s conjecture for monotone thrackles*](https://doi.org/10.4169/amer.math.monthly.118.06.544), *American Mathematical Monthly* 118 (2011), 544–548; [author copy](https://cs.nyu.edu/~pach/publications/monotonethrackle110209.pdf), §1, pp. 1–2: the drawing convention, the straight-segment bound in the paragraph preceding Theorem 1, and Perles’s proof of Theorem 1 for vertices in general position.
- L. Lovász, J. Pach, and M. Szegedy, [*On Conway’s Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376; [author copy](https://lovasz.web.elte.hu/morepapers/thrackle.pdf), §1, p. 2, the paragraph after the conjecture, which records the straight-line case and cites Hopf–Pannwitz, Fenchel–Sutherland, and Pach–Agarwal.
- R. Fulek and J. Pach, [*A computational approach to Conway’s thrackle conjecture*](https://doi.org/10.1016/j.comgeo.2011.02.001), *Computational Geometry* 44 (2011), 345–355; [authors’ copy of the proceedings edition](https://users.renyi.hu/~pach/publications/thrackleLNCS0080910.pdf), §1, p. 3, paragraph beginning “For thrackles drawn by straight-line edges,” which records the earlier formulations and credits Erdős and Perles for the graph form.
