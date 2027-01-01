# Schreier index formula

Let $F$ be free on a finite basis with $k$ elements and let $H\le F$ have finite index $n=[F:H]$. Then $H$ has a finite free basis, whose size $r$ satisfies

$$r+n=nk+1.$$

Equivalently $r=1+n(k-1)$ with the subtraction taken in the integers. This formulation includes $k=0$: then $F=H=1$, $n=1$ and $r=0$.

## Depends on

- [Free group](../free-group.md)
- [A basis specified by a free-group isomorphism](../indexed-free-bases-of-groups/basis-data.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Index of a subgroup](../../group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [Nielsen–Schreier theorem](../free-groups-and-actions-on-trees/nielsen-schreier-theorem.md), for freeness of $H$
- [Counting the generator positions outside the coset tree](schreier-bases-and-subgroup-presentations/count-of-schreier-generator-positions.md), for the counts of vertices, labelled edges and edges outside the tree in the right-coset Schreier graph
- [Reduced-word normal form](../reduced-words-and-normal-forms/normal-form-for-free-groups.md), for the words labelling the tree paths
- [The free basis associated to a Schreier transversal](schreier-bases-and-subgroup-presentations/explicit-schreier-basis.md), for the basis as a set of nonidentity factors
- [Recognition and inversion of the Schreier factor map](recognition-and-inversion-of-the-schreier-factor-map.md), for the distinctness of the nonidentity factors at different positions
- [An alphabet bijection constructed from a free-group isomorphism](../comparing-free-generators-via-abelianization/alphabet-bijection.md), for comparing basis sizes

## Background

The covering-graph formulation uses the [maximal-tree basis](schreier-bases-and-subgroup-presentations/maximal-tree-basis-of-a-graph.md) and the [rank of the fundamental group of a finite connected graph](schreier-bases-and-subgroup-presentations/rank-by-vertices-and-edges.md).

## Sources

- nLab, [Nielsen–Schreier theorem, revision 24](https://ncatlab.org/nlab/revision/Nielsen-Schreier+theorem/24), Statement and topological proof of the Schreier index formula.
- George D. Torres, *Combinatorial Group Theory*, Spring 2021, [author-hosted notes](https://web.ma.utexas.edu/users/gdavtor/notes/comb_group_theory.pdf), Proposition 2.6 (the Schreier index formula and its covering-graph proof).
