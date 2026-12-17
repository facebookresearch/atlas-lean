# The connected sum of twelve copies of S²×S² is algorithmically unrecognizable

There is no algorithm that decides, given a triangulation of a closed $4$-manifold, whether it is homeomorphic to the connected sum $\#_{12}(S^2 \times S^2)$ of twelve copies of $S^2 \times S^2$. This is Gordon's sharpening of Markov's theorem.

Let $\#_{12}(S^2 \times S^2)$ denote the connected sum of $12$ copies of $S^2 \times S^2$, a closed simply connected smooth $4$-manifold.

**Theorem (Gordon).** There is no algorithm that takes as input a triangulation of a closed $4$-manifold $X$ and decides whether $X$ is homeomorphic to $\#_{12}(S^2 \times S^2)$.

Conventions: the input is a finite simplicial complex whose realization is a closed $4$-manifold; the target manifold is fixed. Markov's argument shows that $\#_k(S^2 \times S^2)$ is unrecognizable whenever a $k$-relator Adjan–Rabin set exists, and earlier work gave $k = 14$; the statement with $k = 12$ is Gordon's, up to homeomorphism. Whether $S^4$ is recognizable is open.

## Depends on

- [Algorithmic recognition problem for a manifold](recognition-problem-for-a-manifold.md)
- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Closed manifold, not required to be connected](../closed-topological-manifold.md)
- [Homeomorphism](../../topological-spaces/homeomorphism.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Coprime orders in the abelianization give an Adjan–Rabin set](adjan-rabin-coprime-orders.md)
- [Omitting one auxiliary handle saves one sphere-product summand](gordon-one-fewer-auxiliary-handle.md)

## Expansion

Lemma 2.1 gives an $(m+1)$-relator Adjan–Rabin set under its word-problem and coprime-order hypotheses. A $k$-relator Adjan–Rabin set is a recursively enumerable family of finite presentations with exactly $k$ relators each on which triviality of the presented group is undecidable. The specialization in Theorem 2.2 requires verifying that Borisov’s modified 12-relator presentation, with $u=4$ and $v=5$, still has an undecidable word problem and that the abelianized images of $d$ and $e$ have orders dividing $3$ and $4$, respectively. These facts give the coprime orders and hence a 13-relator Adjan–Rabin set. The construction in the proof of Lemma 2.1 produces presentations with two generators.

The shared handlebody definition describes the generator one-handles, the zero-framed relator two-handles, and the disk-bounding auxiliary attachments. The boundary pages state the equivalences in Lemmas 3.1 and 3.2. The geometric argument identifies each boundary’s fundamental group with $G_P$. When $G_P$ is trivial, the auxiliary circles can be isotoped to circles dual to the corresponding one-handle co-cores and the paired handles cancel. With all auxiliary handles attached this leaves a five-ball with $k$ zero-framed relator handles. With one auxiliary attachment omitted, one one-handle remains and the relator circles have winding numbers with greatest common divisor $1$ in $S^1\times D^4$. Slides of relator handles implement integer subtractions, giving winding numbers $(1,0,\ldots,0)$ after reordering. The handle with winding number $1$ cancels the last one-handle, leaving a five-ball with $k-1$ zero-framed two-handles, whose boundary is the corresponding connected sum of sphere products.

The algorithmic reduction requires an effective PL construction that turns a presentation into a finite triangulation of the modified boundary. Gordon refers to Boone, Haken, and Poenaru for those details. With that construction, Theorem 2.2 and Lemma 3.2 at $k=13$ reduce triviality on the 13-relator family to recognition of $\#_{12}(S^2\times S^2)$, as asserted in Theorem 1.1.

## Sources

- Cameron McA. Gordon, *On the homeomorphism problem for 4-manifolds*, New Zealand J. Math. 52 (2022), 821–826, https://doi.org/10.53733/205, read in the author copy arXiv:2106.06006v1, whose numbering is used here: the statement is Theorem 1.1 in Section 1, the algebraic step is Lemma 2.1 and Theorem 2.2 in Section 2, and Markov's lemma and its modification are Lemmas 3.1 and 3.2 in Section 3.
