# A finite group acting on a tree fixes a vertex or an edge

Let a finite group $G$ act by graph automorphisms on a non-empty tree $T$, a connected undirected simple graph without cycles. Inversions, elements exchanging the two endpoints of an edge, are allowed. Then some vertex of $T$ is fixed by every element of $G$, or some edge $\{v,v'\}$ of $T$ is mapped to itself by every element of $G$ (possibly with its endpoints exchanged).

## Depends on

- [Action of a monoid or a group on a set](../../permutation-groups/group-actions/group-action.md)
- [Graph action](../../../GraphTheory/algebraic-graph-theory/cayley-graphs-and-graph-symmetry/schottky-groups-acting-on-trees/graph-action.md)
- [Trees and edge inversions (oriented-edge convention)](../../../Geometry/geometric-group-theory/bass-serre-theory/serre-graph-and-inversion-free-action.md)
- [Fixed points of an action](../../permutation-groups/group-actions/fixed-points-of-an-action.md)

## Proof depends on

- [Fixed vertices after subdividing the edges of a tree](fixed-vertices-after-subdivision.md)
- [Lagrange's theorem](../../group-basics/lagrange-theorem.md)
- [A finite-index vertex stabilizer gives a finite orbit subtree](finite-subtree-spanned-by-a-vertex-orbit.md)
- [Invariance of the subtree spanned by a vertex orbit](invariance-of-the-orbit-subtree.md)
- [All automorphisms of a finite tree preserve its centre](automorphisms-preserve-the-centre-of-a-finite-tree.md)

## Sources

- Ian J. Leary, *On finite subgroups of groups of type VF*, Geometry & Topology 9 (2005), 1953–1976, [proof of Lemma 19, p. 1969](https://arxiv.org/pdf/math/0510682v1#page=17), for the fixed point of a finite group acting on a tree; see also the [remark after Proposition 8, p. 1960](https://arxiv.org/pdf/math/0510682v1#page=8) on fixed points in simplex interiors.
- Christian Rosendal, *A topological version of the Bergman property*, Forum Mathematicum 21 (2009), 299–332. For the vertex-or-edge convention and reduction to actions without inversions, see Definition 3.2 and §8, p. 28, immediately after Theorem 8.4, in the numbering of the [author's version](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Property%28OB%2910.pdf).
- Clara Löh, *Geometric Group Theory*, Universität Regensburg, [lecture notes of July 29, 2022](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Definitions 2.1.1, 2.1.6 and 2.1.8 and Proposition 3.1.16, p. 62 (the vertex-or-edge statement for a nonempty tree, with the proof left as an exercise).
- Mathlib, [`SimpleGraph.IsTree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Acyclic.lean#L56) and [`SimpleGraph.Connected`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Connectivity/Connected.lean#L320-L322), for the convention that connectedness includes nonemptiness.
