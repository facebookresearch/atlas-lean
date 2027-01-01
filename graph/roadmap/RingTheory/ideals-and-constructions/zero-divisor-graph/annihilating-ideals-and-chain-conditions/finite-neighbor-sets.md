# Finiteness detected by the neighbors of every ideal vertex

Let $R$ be a commutative ring with identity whose annihilating-ideal graph $\mathbb{AG}(R)$ has at least one vertex. The following conditions are equivalent:

1. The vertex set of $\mathbb{AG}(R)$ is finite.
2. The set of all ideals of $R$, including $0$ and $R$, is finite.
3. For each vertex $I$ of $\mathbb{AG}(R)$, the set of vertices $J$ with $J\ne I$ and $IJ=0$ is finite.

Condition 3 asserts finiteness separately for each neighbor set; it does not assume a common bound on their sizes.

## Depends on

- [The graph of ideals with nonzero annihilator](ideal-vertices.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [Descending chains of ideal vertices detect Artinianness](descending-chains.md)
- [The ideal vertices of an Artinian ring](artinian-ideal-vertices.md)
- [Finite neighbor sets give finitely many subideals](finite-subideals-from-neighbors.md)
- [A minimal ideal in a local ring is adjacent to every other vertex](local-minimal-ideal-neighbors.md)
- [Finite neighbor sets of coordinate ideals give finitely many ideals](product-coordinate-neighbors.md)
- [First isomorphism theorem for modules](../../../../Algebra/modules/first-isomorphism-theorem-modules.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Structure theorem: an Artinian ring is a finite product of Artinian local rings](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-product-of-local-rings.md)

## Proof

If the vertex set is finite, it satisfies the descending chain condition under inclusion. The nonempty graph guarantees that $R$ is not a domain, so the descending-chain criterion makes $R$ Artinian. Every nonzero proper ideal of an Artinian ring is a vertex, and a vertex cannot be the unit ideal. Adding $0$ and $R$ therefore gives a finite set of ideals. If there are finitely many ideals, then every neighbor set is finite because its members are ideals.

Now assume every neighbor set is finite. Choose a vertex $V$ and a nonzero element $x\in V$. The principal ideal $I=Rx$ is a vertex because the nonzero annihilator of $V$ also annihilates $I$. Put $J=\operatorname{Ann}_R(I)=\{r\in R:ra=0\text{ for every }a\in I\}$. The subideal lemma shows that $I$ and $J$ each have finitely many subideals. Multiplication by $x$ gives an isomorphism $R/J\cong I$ of $R$-modules. Thus $J$ and $R/J$ are Artinian modules. As in the descending-chain argument, a descending chain of ideals of $R$ has eventually constant intersections with $J$ and eventually constant images in $R/J$. If two nested ideals have the same intersection and image, each element of the larger ideal differs from an element of the smaller by an element in their common intersection. Thus the ideals are equal, so the chain stabilizes and $R$ is Artinian.

If $R$ is local, its maximal ideal is nonzero: otherwise $R$ would be a field and the graph would have no vertices. Choose a minimal nonzero subideal $L$ of $I$, which exists because $I$ has finitely many subideals. It is also minimal among the nonzero ideals of $R$, since every ideal contained in $L$ is contained in $I$. The local minimal-ideal lemma makes $L$ adjacent to every other vertex. The vertex set is therefore $L$ together with its finite neighbor set.

If $R$ is not local, the decomposition theorem for Artinian rings expresses $R$ as a product of at least two nonzero Artinian local rings. Grouping the factors gives $R\cong R_1\times R_2$ with both factors nonzero. The two coordinate ideals have finite neighbor sets, so the coordinate-ideal lemma gives finitely many ideals of $R$. In particular, there are finitely many vertices.

## Remarks

The cited text is the arXiv preprint. The nonempty-graph hypothesis makes explicit the positive vertex count used in the proof on p. 5. For a domain, the graph is empty, so condition 3 is vacuous and does not imply that the domain has finitely many ideals.

## Sources

- M. Behboodi and Z. Rakeei, [*The Annihilating-Ideal Graph of Commutative Rings I*](https://arxiv.org/pdf/0808.3187v2), arXiv:0808.3187v2 (2011), §0, p. 2 for vertices and adjacency; §1, Theorem 1.1, pp. 3–4, Proposition 1.3, p. 4, and Theorem 1.4, pp. 4–5.
