# Translation-like integer actions on infinite finitely generated groups

Let $G$ be infinite and finitely generated. There is a free right action $*$ of $\mathbb Z$ on $G$ for which the displacements $g^{-1}(g*1)$, as $g$ ranges over $G$, form a finite set. This is a translation-like action of $\mathbb Z$.

If $G$ has solvable word problem, such an action can be chosen computable with decidable orbit membership. Given a word for $g$ and an integer $n$, one can output a word for $g*n$; given two words, one can decide whether their values belong to the same orbit.

## Depends on

- [Finitely generated group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Action of a monoid or a group on a set](../../../GroupTheory/permutation-groups/group-actions/group-action.md): write the right action $g*n$ as the left action $n\cdot g=g*(-n)$ on the underlying set of $G$.
- [Equivalence of points under a group action](../../../GroupTheory/permutation-groups/group-actions/orbits-stabilizers-and-blocks/the-orbit-equivalence-relation/same-orbit.md): test whether the two input words represent points in the same orbit of this left action.
- [Solvable word problem](../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Word distance of a finite subset of a group](../actions-and-coarse-geometry/hilbert-space-compression/word-dist.md): paths and distances in the Cayley graph of a finite generating set.
- [Word balls of a finite generating family are finite](../growth-types-and-exponential-growth/generators-and-growth-functions/finite-word-length-le.md): steps of bounded length have finitely many displacements.
- [Selection for r.e. relations](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/exists-partrec-choose.md): with a solvable word problem, find each longer finite path by a search.

## Sources

- S. Barbieri and N. Carrasco-Vargas, [*Medvedev degrees of subshifts on groups*](https://arxiv.org/abs/2406.12777v2), Theoretical Computer Science 1086 (2026), 116251, arXiv:2406.12777v2 numbering, Definition 2.1, p. 3, §4.3, pp. 10–11 (including Definition 4.13), the statement of Seward’s result immediately before Corollary 4.18, p. 13, and Theorem 5.5, p. 18.
