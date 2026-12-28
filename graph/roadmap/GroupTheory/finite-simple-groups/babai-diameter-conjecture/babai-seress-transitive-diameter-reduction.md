# Babai–Seress reduction of transitive permutation group diameter to alternating factors

Every transitive permutation group $G \le S_n$ ($n \ge 2$) satisfies $\mathrm{diam}(G) \le \exp\bigl(C (\log n)^3\bigr)\, \mathrm{diam}(A_k)$, where $A_k$ is the largest alternating composition factor of $G$.

There exists an absolute constant $C > 0$ such that for every integer $n \ge 2$ and every transitive permutation group $G \le S_n$,

$$\mathrm{diam}(G) \le \exp\!\left(C (\log n)^3\right) \cdot M(G),$$

where $M(G) = \mathrm{diam}(A_k)$ if $A_k$ ($k \ge 5$) is the largest alternating composition factor of $G$, and $M(G) = 1$ if $G$ has no alternating composition factor of degree at least $5$.

## Depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Symmetric group: the group of permutations of a set](../../automorphisms/automorphism-groups/symmetric-group.md), for the symmetric group on the underlying set of points
- [Subgroup](../../group-basics/subgroup.md), for permutation groups as subgroups of the symmetric group
- [Transitive action](../../permutation-groups/group-actions/transitive-action.md), for the transitivity hypothesis on the point action
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)
- [Composition factors via subnormal subgroups](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/is-composition-factor.md), for the composition factors that define the multiplier

## Proof depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)
- [The alternating group on a finite set with at least five elements is simple](../../permutation-groups/symmetric-groups/simplicity-of-alternating-groups/alternating-group-simple.md)
- [Every finite group has a composition series](../composition-series-and-the-holder-program/every-finite-group-has-a-composition-series.md)
- [Jordan–Hölder theorem](../composition-series-and-the-holder-program/jordan-holder-theorem.md), for independence of the factors from the choice of series
- [Classification of finite simple groups](../composition-series-and-the-holder-program/classification-of-finite-simple-groups.md), for the possible isomorphism types of simple factors
- [Primitive and imprimitive actions](../../permutation-groups/finite-permutation-groups/wreath-products-primitive-actions/primitive-action.md), for the distinction by invariant partitions
- [Embedding an imprimitive permutation group in a wreath product](../../permutation-groups/finite-permutation-groups/wreath-products-primitive-actions/imprimitive-wreath-embedding.md), for the actions on the set of blocks and within a block
- [Undirected Schreier coset multigraph of a finite group](../../generation/finite-cayley-and-schreier-graphs/schreier-coset-graph.md), for the graph on right cosets of a block stabilizer
- [Schreier generators from a finite right transversal](../../free-groups/subgroups-of-free-groups/schreier-bases-and-subgroup-presentations/generation-by-schreier-factors.md), for generators of block stabilizers and kernels of block actions
- [Quotient projection bounds Schreier graph diameter by Cayley graph diameter](../../generation/finite-cayley-and-schreier-graphs/schreier-graph-diameter-upper-bound.md)

## Expansion

- The diameter reduction from transitive imprimitive groups to primitive constituents, including the diameter bound for the kernel of the action on blocks.
- The O'Nan–Scott classification of finite primitive permutation groups.
- The $\exp(O((\log n)^3))$ diameter bound for non-alternating simple composition factors of primitive permutation groups of degree at most $n$.
- The cumulative word-length bound for the stabilizer chain and subnormal series, with a single multiplier $M(G)$ regardless of the number of alternating factors.

## Sources

- L. Babai and Á. Seress, *On the diameter of permutation groups*, European J. Combin. 13(4) (1992), 231–243, Theorem 1.4, [DOI: 10.1016/s0195-6698(05)80029-0](https://doi.org/10.1016/s0195-6698(05)80029-0).
- H. A. Helfgott and Á. Seress, *On the diameter of permutation groups*, Ann. of Math. 179(2) (2014), 611–658, Theorem 1.1, [DOI: 10.4007/annals.2014.179.2.4](https://doi.org/10.4007/annals.2014.179.2.4).
