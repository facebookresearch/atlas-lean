# How little space a curvature-controlled boundary can enclose

Let $V\subset\mathbb R^3$ be a bounded solid including its boundary, where $\partial V$ is a nonempty connected smooth compact embedded surface without boundary. Write $r(V)$ for the radius of its largest enclosed ball. A bound on the absolute principal curvatures controls local bending but does not prescribe the topology of the boundary or how close different sheets may come to one another.

## Expansion

- For a compact solid, $r(V)=\max_{c\in V}\operatorname{dist}(c,\partial V)$. Under a two-sided bound $|k_i|\leq\Lambda$ with $\Lambda>0$, dilate the solid by $\Lambda$: it now satisfies the unit curvature bound and its inradius is $\Lambda r(V)$. Thus an inradius guarantee $a$ at unit bound gives $a/\Lambda$ at the original scale. The sign of the chosen unit normal is immaterial.
- Under $|k_1|,|k_2|\leq 1$ it is **not** true that every such $V$ contains a unit ball. Distinct almost parallel sheets can leave only narrow passages. In the model cross-section the largest disc in the bounded gap between three pairwise externally tangent unit discs has radius $2/\sqrt{3}-1$, the circumradius of the equilateral triangle of their centres minus one.
- Distinguish the stages of Lagunov’s example. A rotational precursor has three separate spherical boundary components. Reconnecting appropriate pairs of flat patches yields a body with connected boundary of genus two, still within the curvature bound and with inradius as close to $2/\sqrt{3}-1$ from above as desired. The final body is not required to retain rotational symmetry. The disconnected precursor alone would not disprove the connected-boundary assertion.
- For bounded solids with connected smooth closed boundary satisfying the same curvature bound, the sharp **infimum** of the inradii is $2/\sqrt{3}-1$. The examples supply the upper bound on that infimum; the matching lower bound is a separate result. Neither assertion requires that a body attain the infimum.
- Fix the genus $k\geq1$ of the boundary surface, but do not prescribe the topology of the enclosed solid. The sharp infimum is still $2/\sqrt{3}-1$ for each such $k$, including $k=1,3,4$. This is a result about that whole class, not a consequence of counting tubes in the genus-two construction. Requiring the solid to be a ball with $k$ handles is a stronger condition on the embedding. For a spherical boundary the sharp infimum is instead $\sqrt{3/2}-1$; an infimum need not be attained.

## Depends on

- [Inradius as a supremum of enclosed-ball radii](../brunn-minkowski-and-pr-kopa-leindler-inequalitie/root-bounds-for-steiner-polynomials/inradius.md)
- [The second form on tangent directions at a regular defining level](../../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-second-fundamental-form.md)

## Sources

- [Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §11C, Question 11.12 and the construction and Exercise 11.14, pp.101–103; comment following the semisolution of 11.14, p.196. The text attributes optimality and the stronger topology-sensitive bounds to Lagunov and Fet. It illustrates the genus-two construction; that construction is not a proof of every bound it reports.
- [V. N. Lagunov and A. I. Fet, *Extremal problems for surfaces of prescribed topological type (1)*, English translation](https://arxiv.org/pdf/1903.01224v1), introduction, pp.1–2 of the translation: Theorems 1 and 4 and the paragraph following Theorem 4. Their $H_k$ fixes the boundary surface, not the solid it bounds; the result for $H_k$ is recalled there from earlier work. For spherical boundaries use the two-dimensional case of Theorem 4.
