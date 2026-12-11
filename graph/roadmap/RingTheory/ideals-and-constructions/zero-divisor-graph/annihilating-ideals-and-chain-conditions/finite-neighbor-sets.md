# Finiteness detected by the neighbors of every ideal vertex

Let $R$ be a commutative ring with identity whose annihilating-ideal graph has at least one vertex. The following are equivalent:

1. The vertex set of $\mathbb{AG}(R)$ is finite.
2. There are finitely many ideals of $R$, including $0$ and $R$.
3. For each vertex $I$, the set of other vertices $J$ satisfying $IJ=0$ is finite.

The third condition is finiteness of each neighbor **set**, not a common numerical bound on the degrees.

## Depends on

- [The graph of ideals with nonzero annihilator](ideal-vertices.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Degree of a vertex](../../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md), for the neighbor set counted by degree in the finite case.

## Proof depends on

- [Descending chains of ideal vertices detect Artinianness](descending-chains.md)
- [The ideal vertices of an Artinian ring](artinian-vertices.md)
- [First isomorphism theorem for modules](../../../../Algebra/modules/first-isomorphism-theorem-modules.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Structure theorem: an Artinian ring is a finite product of Artinian local rings](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-product-of-local-rings.md)

## Expansion

The annihilator of a principal vertex and the principal ideal itself each have finitely many subideals if all neighbor sets are finite. Pass from their descending chain conditions to an Artinian ring. In the local case use a minimal ideal; in the product case use the two coordinate ideals to bound the numbers of ideals in both factors. The counting arguments for the two cases remain to be formalized.

## Sources

- M. Behboodi and Z. Rakeei, [*The Annihilating-Ideal Graph of Commutative Rings I*](https://arxiv.org/pdf/0808.3187v2), arXiv:0808.3187v2 (23 February 2011), §1, Theorem 1.4, pp. 4–5; the proof on p. 5 starts the finite-graph implication with a positive number of vertices. Published in *Journal of Algebra and Its Applications* 10 (2011), 727–739.
