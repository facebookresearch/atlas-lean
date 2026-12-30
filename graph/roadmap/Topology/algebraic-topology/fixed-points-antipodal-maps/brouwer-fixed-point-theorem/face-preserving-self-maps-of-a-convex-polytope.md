# Continuous self-maps of a convex polytope that preserve the faces are surjective

Let $P$ be the convex hull of a nonempty finite set of points in a finite-dimensional real normed space, and let $f\colon P\to P$ be a continuous map with $f(F)\subseteq F$ for every face $F$ of $P$. Then $f(F)=F$ for every face $F$. In particular $f$ is surjective.

## Depends on

- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md)

## Proof depends on

- [A face of a polytope is the convex hull of the vertices it contains](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/eq-convex-hull-inter-of-mem-faces.md), so that each nonempty face is a polytope
- [A face of a face of a polytope is a face of the polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/mem-faces-of-is-exposed.md), to restrict the map to a face
- Brouwer's fixed-point theorem for a nonempty compact convex set in a finite-dimensional real normed space: `exists_fixedPoint` in `library/MathlibExt/Analysis/Convex/BrouwerFixedPoint.lean`
- [Interior relative to the affine span](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/relative-interior-and-boundary/interior-relative-to-the-affine-span.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md), for the faces through the points of the relative boundary
- [The dilation gauge of a set](../../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/minkowski-functionals/the-dilation-gauge-of-a-set.md), for the projection to the relative boundary

## Related results

- [Knaster–Kuratowski–Mazurkiewicz lemma](../../../../Geometry/convex-geometry/combinatorial-convexity/kkm-lemma.md). For the standard simplex it gives the result directly: for a point $y$ of the simplex the closed sets $\{x:f(x)_i\ge y_i\}$ satisfy the hypothesis of the lemma, and a common point of these sets is mapped to $y$.

## Expansion

If a point $y$ in the relative interior of $P$ is not a value of $f$, a good expansion sends $x$ to the boundary point of $P$ that is opposite to $f(x)$ as seen from $y$, and applies Brouwer's theorem to this map.

- Source check: look for a published statement and cite it with an exact locator.

## Sources

- B. Knaster, C. Kuratowski and S. Mazurkiewicz, "Ein Beweis des Fixpunktsatzes für $n$-dimensionale Simplexe", *Fundamenta Mathematicae* 14 (1929), 132–137, for the lemma named above, as background.

The statement and its proof are derived here.
