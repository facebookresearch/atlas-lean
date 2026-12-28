# Quadrant non-tilability is equivalent to non-tilability of all striped gridlike structures

Let $T$ be any finite nonempty set of tile types. The quadrant grid $G$ has domain $\mathbb N^2$, where $\mathbb N=\{0,1,2,\ldots\}$. Its only $H$-edges are $((i,j),(i+1,j))$, and its only $V$-edges are $((i,j),(i,j+1))$, for $i,j\in\mathbb N$.

A structure with nonempty domain $A$, binary symbols $H,V$, and four distinct unary symbols $C,U,P,Q$ is striped and gridlike when all of the following hold:

- For every $a\in A$, both an $H$-successor and a $V$-successor exist.
- For every $a,b,c,b',c'\in A$, the edges $V(a,b)$, $H(b,c)$, $H(a,b')$, and $V(b',c')$ together imply $c=c'$.
- The predicates $P$ and $Q$ name distinct singletons, and $U$ names their union.
- For all $a,b\in A$, $H(a,b)$ implies $C(a)\leftrightarrow C(b)$, and $V(a,b)$ implies $C(a)\leftrightarrow\neg C(b)$.

Then $G$ is not $T$-tilable if and only if the $\{H,V\}$-reduct of every striped gridlike structure is not $T$-tilable. The reduct retains the domain and the two edge relations and discards the unary predicates.

## Depends on

- [Tilability of relational structures](tilability-of-relational-structures.md)

## Proof depends on

- [The quadrant grid maps into every striped gridlike structure](quadrant-grid-homomorphism.md)

## Sources

- J. Kontinen, A. Kuusisto and J. Virtema, "Decidability of Predicate Logics with Team Semantics", MFCS 2016, doi:10.4230/LIPIcs.MFCS.2016.60; arXiv:1410.5037v2, Section 4, definition of the grid (p. 8), Definition 13, equation (2), and Lemma 15 (p. 9).
