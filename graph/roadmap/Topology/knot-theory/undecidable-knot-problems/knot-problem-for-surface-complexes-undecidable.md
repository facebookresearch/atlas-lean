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
- [The finite set of walks of length n between two vertices](../../../GraphTheory/paths-cycles-connectivity/enumerating-graph-walks-of-a-prescribed-length/the-finite-set-of-walks-of-length-n-between-two.md): enumeration of walks of a given length in the graph of triangle moves at a fixed subdivision.
- [Reachability by a walk shorter than the vertex count](../../../GraphTheory/paths-cycles-connectivity/reachability-by-a-walk-shorter-than-the-vertex-c/reachability-by-a-walk-shorter-than-the-vertex-count.md): reachability of a disk-bounding curve from the input curve in the finite graph of triangle moves at that subdivision.

## Expansion

The linked construction pages specify how the annuli, square, and relator disks form $K(G)$ and how a word gives the simple closed curve $c(w)$. The elementary-edit lemma treats both a slide across a relator disk and the insertion or removal of an adjacent inverse pair within the annular part. The fundamental-group computation identifies the based homotopy class of $c(w)$ with the element represented by $w$.

- Effective triangulation compatible with the input curve and enumeration of simple closed edge paths and triangle moves.
- Decision procedure for bounding an embedded disk at a fixed subdivision.
- Search over successive barycentric subdivisions and the sufficiently fine subdivision criterion for unknotting.
- Effective construction of the complex and word curve with rational coordinates on the word arcs and attaching arcs.
- Reduction of identity words to the empty word by relator edits and adjacent inverse pairs.
- Common triangulation for the moves and identification of the empty word curve with the boundary of the square.
- Invariance of free homotopy under triangle moves and null-homotopy of disk boundaries.
- Many-one reduction from the word problem and recursively enumerable hardness of the word problem for finite presentations.

## Sources

- John C. Stillwell, *Unsolvability of the knot problem for surface complexes*, Bull. Austral. Math. Soc. 20 (1979), no. 1, 131–137, https://doi.org/10.1017/S000497270000914X, read in the open-access copy at <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/1606629E4F78A69D919B5F3C4E93774C/S000497270000914Xa.pdf/div-class-title-unsolvability-of-the-knot-problem-for-surface-complexes-div.pdf>: the statement is in the abstract and the paragraph before Theorem 1, and the reduction is Theorem 1 there.
