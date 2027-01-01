# There are fifteen triple transpositions on six letters

Let $Y$ be a set with exactly six elements. Exactly $15$ permutations in $\operatorname{Sym}(Y)$ are products of three disjoint transpositions.

## Depends on

- [Symmetric group: the group of permutations of a set](../symmetric-group.md)
- [Transposition](../../../permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md)

## Proof depends on

- [Full cycle type of a permutation of a finite set, fixed points included](../../../permutation-groups/symmetric-groups/permutation-cycle-type.md)

## Proof

A partition of $Y$ into three unordered pairs gives such a permutation by swapping the elements of each pair. Conversely, the three cycles of length two give back the three pairs. The paper calls these partitions synthemes.

Fix an element $y\in Y$. There are five choices for the partner of $y$. For each first pair, fix one of the four remaining elements; it has three possible partners. The last two elements must form the third pair. Fixing the element to be paired at each step ensures that every partition is counted exactly once, so there are $5\cdot 3=15$ partitions.

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; linked arXiv version, §1.4, p. 3 (definition of a syntheme).
