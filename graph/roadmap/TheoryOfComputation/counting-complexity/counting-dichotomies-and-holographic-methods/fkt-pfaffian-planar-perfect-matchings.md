# FKT Pfaffian algorithm for counting perfect matchings in planar graphs

Every finite planar graph $G$ admits a Pfaffian orientation computable in polynomial time, allowing the number of perfect matchings of $G$ to be computed exactly as the Pfaffian of a skew-symmetric adjacency matrix in polynomial time.

## Statement

Let $G = (V, E)$ be a finite undirected planar graph on $n = 2m$ vertices (with optional edge weights $w : E \to \mathbb{Z}$). There exists an orientation $\vec{G}$ of the edges of $G$, computable in polynomial time, such that every bounded face cycle has an odd number of clockwise-oriented edges (*Pfaffian orientation*). For the associated skew-symmetric weighted adjacency matrix $A(\vec{G})$ (with $A_{u, v} = w(u, v)$ if $(u, v) \in \vec{G}$ and $-w(u, v)$ if $(v, u) \in \vec{G}$),

$$
\bigl|\operatorname{Pf}(A(\vec{G}))\bigr| = \sqrt{\det(A(\vec{G}))} = \sum_{M \text{ perfect matching of } G} \prod_{e \in M} w(e)
$$

for nonnegative weights $w$. Thus counting perfect matchings in planar graphs lies in $\mathrm{FP}$, contrasting sharply with Valiant's $\#\mathrm{P}$-completeness of the general $0$-$1$ permanent.

## Expansion

- The signed expansion of the Pfaffian over perfect matchings and the identity $\operatorname{Pf}(A)^2 = \det(A)$ for skew-symmetric integer matrices of even order.
- Agreement of the Pfaffian signs of two perfect matchings when each alternating cycle in their symmetric difference is oddly oriented.
- The relation between clockwise parity on bounded faces and odd orientation of those alternating cycles (an odd number of edges in each traversal direction).
- A linear-time bound for finding a clockwise-odd orientation of a plane graph and a polynomial-time bound for exact evaluation of the weighted matching sum.

## Depends on

- [Perfect matching of a simple graph](perfect-matching-subgraph.md)
- [The 0-1 permanent counts perfect matchings](../complexity-of-the-permanent/permanent-boole-eq-card.md)

## Proof depends on

- [Degrees in the symmetric difference of two perfect matchings](perfect-matching-difference-degrees.md)
- [Alternation in the symmetric difference of two perfect matchings](perfect-matching-difference-alternation.md)
- [The 0-1 permanent counts perfect matchings](../complexity-of-the-permanent/permanent-boole-eq-card.md)

## Background

- [The permanent is #P-complete (Valiant)](../complexity-of-the-permanent/permanent-sharp-p-complete.md): Counting perfect matchings on general bipartite graphs is $\#\mathrm{P}$-complete.

## Sources

- P. W. Kasteleyn, "Dimer statistics and phase transitions", *Journal of Mathematical Physics* 4(2):287–293, 1963, [https://doi.org/10.1063/1.1703953](https://doi.org/10.1063/1.1703953).
- L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009, Chapter 8, Theorem 8.3.2, [https://doi.org/10.1090/chel/367](https://doi.org/10.1090/chel/367).
