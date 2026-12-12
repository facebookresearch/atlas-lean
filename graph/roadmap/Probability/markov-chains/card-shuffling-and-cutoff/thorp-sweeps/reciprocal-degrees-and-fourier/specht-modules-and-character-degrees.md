# Complex Specht modules and their character degrees

Let $n\ge 1$. For each partition $\lambda\vdash n$, let $t$ be a bijective filling of its Young diagram by $1,\ldots,n$. The group $S_n$ acts by relabelling on the complex permutation space on row tabloids of shape $\lambda$. The polytabloid of $t$ is the sum of the column-stabilizer translates of its row tabloid, with each term weighted by the sign of its permutation. Let $S^\lambda$ be the span of the $S_n$-translates of that polytabloid.

The modules $S^\lambda$ are irreducible, pairwise nonisomorphic, and exhaust the irreducible complex representations of $S_n$ up to isomorphism. Writing $\chi_\lambda$ for the character of $S^\lambda$, its degree is $\chi_\lambda(1)=\dim_{\mathbb C} S^\lambda$. A basis of $S^\lambda$ is given by the polytabloids of the standard tableaux of shape $\lambda$, whose entries increase along rows and down columns. The one-row and one-column shapes give the trivial and sign representations, respectively.

## Depends on

- [Tabloid Specht modules and all-copy subgroups on occupied boards](../occupied-board-specht-model.md)
- [Character of a representation](../../../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)
- [Standard Young tableau (zero-based indexing)](../../../../../Combinatorics/catalan-numbers-lattice-paths/motzkin-numbers/humps-and-peaks-in-motzkin-paths/is-standard-young-tableau.md)

## Proof depends on

- [Dominance order on partitions](../../../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/dominates.md)
- [James' submodule theorem](james-submodule-theorem.md), for the irreducibility of each $S^\lambda$.
- [Dominance criterion for homomorphisms into permutation modules](dominance-criterion-for-specht-homomorphisms.md), for their pairwise non-isomorphism.
- [The number of irreducible characters equals the number of conjugacy classes](../../../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/card-irr-characters-eq-card-conj-classes.md) and [the conjugacy classes of a symmetric group are its cycle types](../../../../../NumberTheory/zeta-l-functions/multiple-zeta-values/q-analogues-of-multiple-zeta-values/part-01/exists-conj-classes-perm-equiv-partition.md), for the exhaustion.
- [The standard polytabloid basis of a Specht module](standard-polytabloid-basis.md), for the basis and hence the degree, whose count is [the number of standard Young tableaux](../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/syt-count.md).

## Sources

- B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric Functions*, 2nd ed., Graduate Texts in Mathematics 203, Springer (2001), [DOI](https://doi.org/10.1007/978-1-4757-6804-6). Chapter 2: Definition 2.3.2 (p. 61), Definition 2.3.4 and Proposition 2.3.5 (p. 62) for the model and cyclic span; Examples 2.3.6–2.3.7 (pp. 62–63) for the row and column; Theorem 2.4.6 and its proof (p. 66) for the complex classification; Definition 2.5.1 (p. 66) and Theorem 2.5.2 (p. 67) for the standard basis, restated in Theorem 2.6.5(1)–(2) (p. 74). Chapter 1, Definition 1.8.1 (p. 30) for the character as trace.
