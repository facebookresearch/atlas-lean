# When local bending determines a convex side

A convex surface in three-space is understood here as a boundary: it is the **solid**, not the surface, that contains chords. Write $K$ for the product of the principal curvatures. At a point where $K>0$, choose the unit normal $N$ so that $-dN$ is positive definite; in tangent coordinates the surface then bounds the epigraph of a locally strictly convex function. The question here is whether such local sides form the boundary of one convex solid.

## Expansion

- Prove that a closed convex set $C \subsetneq \mathbb{R}^3$ with nonempty interior is strictly convex if and only if its boundary $\partial C$ contains no nontrivial line segment (stated without proof in Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 12B, p. 106).
- Prove that the complement of a nonempty connected properly embedded smooth surface $\Sigma \subset \mathbb{R}^3$ without boundary has exactly two connected components (used without proof in Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 8D, Claim 8.1, p. 78, citing Hatcher, *Algebraic topology*, 2002).
- Prove that at a point $p$ of a smooth surface $\Sigma \subset \mathbb{R}^3$ where both principal curvatures are positive, the local tangent-normal graph representation $z = f(x, y)$ is strictly convex in a neighborhood of the origin and has a strict local minimum at the origin (Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 12B, Lemma 12.9, pp. 106–107).
- Prove that if a nonempty connected properly embedded smooth surface $\Sigma \subset \mathbb{R}^3$ without boundary has positive Gaussian curvature everywhere, then the closure $R$ of the side into which the positive-curvature normal points is locally strictly convex near every point of $\Sigma$ (Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 12C, proof of Theorem 12.11, p. 107).
- Prove that if a closed connected region $R \subset \mathbb{R}^3$ bounded by a connected properly embedded smooth surface $\Sigma$ is locally strictly convex near every boundary point, then the interior of $R$ is convex and $R$ is strictly convex (Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 12C, proof of Theorem 12.11, pp. 107–108).
- Prove that every compact connected smooth embedded surface without boundary in $\mathbb{R}^3$ with nonnegative Gaussian curvature bounds a convex solid (used without proof in Petrunin and Zamora Barrera, 2025, arXiv:2012.11814v7, Section 12C, p. 107, citing Gomes, "On isometric immersions with semidefinite second quadratic forms", 1983; Hadamard, "Sur certaines propriétés des trajectoires en dynamique", 1897; and Sacksteder, "On hypersurfaces with no negative sectional curvatures", 1960).

- For a closed convex set $C\subsetneq\mathbb R^3$ with nonempty interior, strict convexity is equivalent to the absence of a nontrivial segment in $\partial C$. Compactness is an extra condition when calling $C$ a convex body; a convex solid with an unbounded boundary is allowed here.
- For a nonempty, connected, properly embedded smooth surface without boundary in $\mathbb R^3$, use separation into two complementary regions to identify the same side all along the surface. Proper means that inverse images of compact sets are compact; an open piece of an embedded sphere need not be proper. Choosing a local unit normal alone does not establish separation.
- If the surface in the preceding case has $K>0$ everywhere, the closure of its locally convex side is globally strictly convex. Along a polygonal path in its interior, a first intervening boundary contact of a chord would contradict local strict convexity. Once convexity is established, the local condition also excludes any boundary segment. This conclusion holds for compact and noncompact proper surfaces, not for a disconnected union of positive-curvature components.
- For a compact connected smooth embedded surface without boundary, $K\geq 0$ still implies that it bounds a convex solid. This is a stronger convexity criterion, not the preceding positive-definite local argument with a weak inequality substituted.
- Strict convexity does not force $K>0$ everywhere. On any nonconstant line, at least one of the coordinate fourth powers is strictly convex and the others are convex. Their sum is therefore strictly convex, so the solid $x^4+y^4+z^4\leq1$ contains the open chord between any two distinct points in its interior. At $(1,0,0)$ the tangent plane of the level surface has zero first coordinate. The Hessian $\operatorname{diag}(12,0,0)$ vanishes on that plane, so both principal curvatures there are zero.

## Depends on

- [Convexity as a condition on the whole set](../../convex-set.md)
- [Strict convexity and the compact-body convention](../ulam-s-floating-body-problem/is-strictly-convex-body.md)
- [The compact convex-boundary condition for an embedding in three-space](../../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/wente-s-shadow-problem/is-convex-embedding.md)
- [Local graphs of regular level sets](../../../differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-graph.md)
- [The second form of a regular level on tangent arguments](../../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-second-fundamental-form.md)

## Sources

- [Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§8D and 9F, pp.77–78 and 88–89 (properness and sides); §§12B–C, pp.105–108, in particular 12.7, 12.9 and Theorem 12.11. The comment on p.107 attributes the compact nonnegative-curvature result separately.
- [Paulin, *Introduction topologique à la géométrie*, Orsay M1](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), §§8.2.3–4, pp.315–322, especially Proposition 8.8, for the normal derivative and its sign; not the global convexity criterion.
