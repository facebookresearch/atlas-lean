# How little space a curvature-controlled boundary can enclose

Let $V\subset\mathbb R^3$ be a bounded solid including its boundary, where $\partial V$ is a nonempty connected smooth compact embedded surface without boundary. Write $r(V)$ for the radius of its largest enclosed ball. A bound on the absolute principal curvatures controls local bending but does not prescribe the topology of the boundary or how close different sheets may come to one another.

## Expansion

- For a compact solid, prove $r(V)=\max_{c\in V}\operatorname{dist}(c,\partial V)$. Under $|k_i|\leq\Lambda$ with $\Lambda>0$, verify that dilation by $\Lambda$ gives the unit curvature bound and inradius $\Lambda r(V)$, so a unit-scale guarantee $a$ becomes $a/\Lambda$ at the original scale. Reversing the normal changes the signs of the principal curvatures but not their absolute values.
- Explain why a connected boundary with $|k_1|,|k_2|\leq1$ need not enclose a unit ball. Nearly parallel sheets can create narrow passages. In the planar model, show that the largest disc in the closure of the bounded gap between three pairwise externally tangent unit discs has radius $2/\sqrt{3}-1$, the circumradius of the equilateral triangle of their centers minus one.
- Construct the rotational precursor with its three separate spherical boundary components and justify the geometric estimates before and after reconnecting the flat patches. The topology of the two stages is given by [Attaching two orientable tubes to three spheres yields a sphere and a torus](three-spheres-first-tubing.md) and [Attaching two orientable tubes to a sphere and a torus yields a genus-two surface](sphere-torus-second-tubing.md). Show that the reconnections can be made smoothly while keeping $|k_i|\leq1$ and the inradius arbitrarily close to $2/\sqrt{3}-1$ from above. The final solid need not retain rotational symmetry, and the disconnected precursor alone is not a counterexample for connected boundaries.
- Separate the upper bound on the infimum, supplied by the genus-two examples once their geometric estimates are established, from the matching lower bound $r(V)\geq2/\sqrt{3}-1$ for every admissible solid with connected boundary. Neither bound requires an example attaining the infimum.
- For every fixed boundary genus $k\geq1$, including $k=1,3,4$, establish the same sharp infimum $2/\sqrt{3}-1$ without prescribing the topology of the solid. The general lower bound applies to each genus, but sharpness in each class needs examples beyond the genus-two tubing count. Requiring the solid itself to be a ball with $k$ handles is a stronger restriction than fixing its boundary genus. For spherical boundary, the homology step gives vanishing first mod-two homology in the bounded complementary region; the geometric and topological steps giving the stronger lower bound $\sqrt{3/2}-1$ and the examples giving its sharpness remain separate. Neither sharp infimum asserts attainment.

## Depends on

- [Inradius as a supremum of enclosed-ball radii](../brunn-minkowski-and-pr-kopa-leindler-inequalitie/root-bounds-for-steiner-polynomials/inradius.md)
- [The second form on tangent directions at a regular defining level](../../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-second-fundamental-form.md)

## Proof depends on

- [Attaching two orientable tubes to three spheres yields a sphere and a torus](three-spheres-first-tubing.md)
- [Attaching two orientable tubes to a sphere and a torus yields a genus-two surface](sphere-torus-second-tubing.md)
- [Vanishing boundary homology forces vanishing first homology inside](boundary-mod-two-homology.md)

## Sources

- [Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §11C, Question 11.12 and the construction and Exercise 11.14, pp.101–103; comment following the semisolution of 11.14, p.196. The text attributes optimality and the stronger topology-sensitive bounds to Lagunov and Fet. It illustrates the genus-two construction; that construction is not a proof of every bound it reports.
- [V. N. Lagunov and A. I. Fet, *Extremal problems for surfaces of prescribed topological type (1)*, English translation](https://arxiv.org/pdf/1903.01224v1), introduction, pp.1–2 of the translation: Theorems 1 and 4 and the paragraph following Theorem 4. Their $H_k$ fixes the boundary surface, not the solid it bounds; the result for $H_k$ is recalled there from earlier work. For spherical boundaries use the two-dimensional case of Theorem 4.
