# Deciding whether a curve in a surface complex is knotted is undecidable

There is no algorithm that decides, for a polygonal simple closed curve $c$ in a finite $2$-dimensional complex $K$, whether $c$ is knotted in $K$; the set of unknotted pairs is complete recursively enumerable.

Let $K$ be a finite surface complex, a finite $2$-dimensional complex in the sense of the source (in the proof, $K$ is triangulated as a $2$-dimensional simplicial complex), and $c$ a simple polygonal closed curve in $K$. Two simple edge paths are *simplicially isotopic* with respect to a simplicial decomposition $\Sigma$ of $K$ if one is obtained from the other by a finite sequence of simple edge paths, each obtained from the previous one by pulling it across a triangle of $\Sigma$ from one side to the other. The curve $c$ is *unknotted* in $K$ if, for some simplicial decomposition of $K$, it is simplicially isotopic to a curve that bounds a disk in $K$, and *knotted* otherwise.

**Theorem (Stillwell).** The set of pairs $(K, c)$ with $c$ an unknotted simple polygonal curve in the finite surface complex $K$ is complete recursively enumerable. Consequently there is no algorithm that decides whether a given simple polygonal curve in a finite surface complex is knotted.

Conventions: knotting is defined through simplicial isotopies in subdivisions of $K$ rather than arbitrary isotopies, because, as in Alexander's example for classical knots, a general isotopy can shrink a knotted arc to a point; by the Hauptvermutung for surface complexes, $c$ is unknotted exactly when it is simplicially unknotted in a sufficiently fine subdivision, for example a high barycentric subdivision.

## Depends on


- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [m-complete for the recursively enumerable sets](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md)

## Proof depends on


- [Novikov–Boone theorem (unsolvability of the word problem)](../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)
- [The simple polygonal curve associated with a word](annular-word-curve.md)
- [Stillwell’s surface complex of a finite presentation](surface-complex-of-presentation.md)
- [An elementary word edit gives a simplicial isotopy](word-edits-give-triangle-moves.md)
- [Word curves realize the presented fundamental group](presentation-complex-fundamental-group.md)

## Expansion

The linked construction pages specify how the annuli, square, and relator disks form $K(G)$ and how a word gives the simple closed curve $c(w)$. The elementary-edit lemma treats both a slide across a relator disk and the insertion or removal of an adjacent inverse pair within the annular part. The fundamental-group computation identifies the based homotopy class of $c(w)$ with the element represented by $w$.

Recognizability still requires the search argument. Start with a triangulation compatible with the input curve. At each fixed subdivision, search the finite graph of simple closed edge paths joined by triangle moves for a vertex that bounds an embedded disk; this uses a decision procedure for disk bounding. Run these searches on successive barycentric subdivisions. The sufficiently fine subdivision criterion ensures that an unknotted curve is eventually detected.

To assemble the reduction, give the effective input-to-output construction, choosing rational coordinates for the word arcs and attaching arcs. For the forward implication, show that a word representing the identity reduces to the empty word by relator edits and insertions or deletions of adjacent inverse pairs. Realize all the moves in a common sufficiently fine triangulation; the empty word gives the boundary of the square. For the reverse implication, use the fundamental-group computation together with the facts that triangle moves preserve the free homotopy class and that a disk boundary is null-homotopic. This yields the many-one reduction. Completeness requires a recursively enumerable hardness result for the finite-presentation word problem; the existing Novikov–Boone dependency supplies the undecidability consequence.

## Sources

- John C. Stillwell, *Unsolvability of the knot problem for surface complexes*, Bull. Austral. Math. Soc. 20 (1979), no. 1, 131–137, https://doi.org/10.1017/S000497270000914X, read in the open-access copy at <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/1606629E4F78A69D919B5F3C4E93774C/S000497270000914Xa.pdf/div-class-title-unsolvability-of-the-knot-problem-for-surface-complexes-div.pdf>: the statement is in the abstract and the paragraph before Theorem 1, and the reduction is Theorem 1 there.
