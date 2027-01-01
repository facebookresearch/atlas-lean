# Delaunay stretch in convex position

Some finite planar set in convex position admits a Delaunay triangulation with stretch factor at least $1.5810$. Every site is a vertex of the convex hull. When several sites lie on a circle with no site inside it, the construction may choose how to triangulate their polygon.

## Idea

Compare the shortest route along edges with the straight line joining its endpoints. A uniform spanner bound asks for one finite constant that bounds this ratio for all pairs, independently of the point set. The [proposed half-pi bound](../the-proposed-half-pi-dilation-bound-in-convex-position.md) prescribes the constant $\pi/2$. Bose et al. report a uniform upper bound in §1, but their construction in §2 already exceeds $\pi/2$ with $18$ sites.

## Statements

- [Delaunay stretch of at least 1.5810 in convex position](convex-position-lower-bound.md)
- [Stretch factor of a Delaunay triangulation](stretch-factor.md)
- [Comparing a circular arc with a detour along a chord](arc-and-chord-comparison.md)
- [An absolute spanning ratio in convex position](absolute-spanning-ratio.md) — the uniform bound, without prescribing its value.

## Sources

- P. Bose, L. Devroye, M. Löffler, J. Snoeyink and V. Verma, *Almost all Delaunay triangulations have stretch factor greater than $\pi/2$*, Computational Geometry 44 (2011), 121–127, §1, pp. 121–122, and §2, Observation 1, Figure 3, Theorem 2 and the sentence following it, pp. 122–123.
