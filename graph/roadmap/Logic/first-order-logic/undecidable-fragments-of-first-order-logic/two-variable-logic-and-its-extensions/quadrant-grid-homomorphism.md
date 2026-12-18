# The quadrant grid maps into every striped gridlike structure

Let $\mathfrak A$ have nonempty domain $A$ and vocabulary consisting of distinct binary symbols $H,V$ and distinct unary symbols $C,U,P,Q$. Suppose the following hold:

- Every $a\in A$ has an $H$-successor and a $V$-successor.
- For all $a,b,c,b',c'\in A$, if $V(a,b)$, $H(b,c)$, $H(a,b')$, and $V(b',c')$ hold, then $c=c'$.
- The interpretations of $P$ and $Q$ are distinct singletons, and $U$ is interpreted as their union.
- For all $a,b\in A$, an edge $H(a,b)$ preserves membership in $C$, whereas an edge $V(a,b)$ reverses it.

Then there is a homomorphism from the quadrant grid to the structure obtained from $\mathfrak A$ by forgetting its unary predicates. Explicitly, writing $\mathbb N=\{0,1,2,\ldots\}$, there exists $f:\mathbb N^2\to A$ such that $H(f(i,j),f(i+1,j))$ and $V(f(i,j),f(i,j+1))$ hold for all $i,j\in\mathbb N$. These are the images of the horizontal and vertical successor edges of the quadrant grid, respectively.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Kontinen, A. Kuusisto and J. Virtema, "Decidability of Predicate Logics with Team Semantics", MFCS 2016, doi:10.4230/LIPIcs.MFCS.2016.60; arXiv:1410.5037v2, Section 4, Definition 13, equation (2), and Lemma 14, p. 9.
