# Multiplicativity of index in a subgroup chain

For subgroups $H\le K\le G$ of a group, write $[B:A]$ for the number of left cosets of $A$ in $B$ if that number is finite, and $0$ if it is infinite. Then $[K:H]\,[G:K]=[G:H]$.

## Idea

In the finite case, picture two nested partitions. Choose a coset of $K$, then count the cosets of $H$ inside it. The same number of smaller pieces appears in each larger piece.

## Statements

- [Indices multiply along a subgroup chain](indices-multiply-along-a-subgroup-chain.md) — `Subgroup.relIndex_mul_index`.
- [The order of a subgroup image divides the order of the subgroup](order-of-a-subgroup-image.md) (`Subgroup.card_map_dvd`)
- [The index of a subgroup image under a surjection divides the original index](index-of-a-subgroup-image.md) (`Subgroup.index_map_dvd`)
- [Finiteness of a group from a subgroup and its cosets](finiteness-of-a-group-from-a-subgroup-and-its-co.md) — identifies when both the coset space and subgroup are finite, so their cardinalities count the pieces and their size.
- [The coset count divides the group cardinality](the-coset-count-divides-the-group-cardinality.md) — records the resulting divisibility of the group cardinality by the number of cosets.
- [Finite index and finite coset spaces](finite-index-and-finite-coset-spaces.md) (`Subgroup.finiteIndex_iff_finite_quotient`)
- [Restricting a finite-index subgroup](restricting-a-finite-index-subgroup.md) — `Subgroup.instFiniteIndex_subgroupOf`.
