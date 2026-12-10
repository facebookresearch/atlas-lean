# FKT Pfaffian algorithm for counting perfect matchings in planar graphs

Every finite planar graph $G$ admits a Pfaffian orientation computable in polynomial time, allowing the number of perfect matchings of $G$ to be computed exactly as the Pfaffian of a skew-symmetric adjacency matrix in polynomial time.

## Statement

Let $G = (V, E)$ be a finite undirected planar graph on $n = 2m$ vertices (with optional edge weights $w : E \to \mathbb{Z}$). There exists an orientation $\vec{G}$ of the edges of $G$, computable in polynomial time, such that every bounded face cycle has an odd number of clockwise-oriented edges (*Pfaffian orientation*). For the associated skew-symmetric weighted adjacency matrix $A(\vec{G})$ (with $A_{u, v} = w(u, v)$ if $(u, v) \in \vec{G}$ and $-w(u, v)$ if $(v, u) \in \vec{G}$),

$$
\bigl|\operatorname{Pf}(A(\vec{G}))\bigr| = \sqrt{\det(A(\vec{G}))} = \sum_{M \text{ perfect matching of } G} \prod_{e \in M} w(e)
$$

for nonnegative weights $w$. Thus counting perfect matchings in planar graphs lies in $\mathrm{FP}$, contrasting sharply with Valiant's $\#\mathrm{P}$-completeness of the general $0$-$1$ permanent.

## Expansion

Factor the Fisher–Kasteleyn–Temperley theorem into four self-contained lemmas:

1. *Pfaffian expansion over perfect matchings*: prove the matching sum $\operatorname{Pf}(A) = \sum_M \operatorname{sgn}(M) w(M)$ and $\operatorname{Pf}(A)^2 = \det(A)$ for every $2m \times 2m$ skew-symmetric matrix $A$.
2. *Even-cycle sign criterion*: prove that two perfect matchings $M_1, M_2$ have the same sign in $\operatorname{Pf}(A(\vec{G}))$ if every alternating cycle of $M_1 \triangle M_2$ is oddly oriented (contains an odd number of edges in each traversal direction).
3. *Planar facial parity lemma*: show that if every bounded face of a plane embedding of $G$ is clockwise-odd, then every cycle enclosing an even number of vertices (in particular every $M_1 \triangle M_2$ cycle) is oddly oriented.
4. *Spanning-tree orientation construction*: orient a spanning tree arbitrarily and orient the remaining dual-tree edges bottom-up to force every bounded face to be clockwise-odd in $O(n)$ time.

## Depends on

- [The 0-1 permanent counts perfect matchings](../complexity-of-the-permanent/permanent-boole-eq-card.md)

## Proof depends on

- [The 0-1 permanent counts perfect matchings](../complexity-of-the-permanent/permanent-boole-eq-card.md)

## Background

- [The permanent is #P-complete (Valiant)](../complexity-of-the-permanent/permanent-sharp-p-complete.md): Counting perfect matchings on general bipartite graphs is $\#\mathrm{P}$-complete.

## Sources

- P. W. Kasteleyn, "Dimer statistics and phase transitions", *Journal of Mathematical Physics* 4(2):287–293, 1963, [https://doi.org/10.1063/1.1703953](https://doi.org/10.1063/1.1703953).
- L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009, Chapter 8, Theorem 8.3.2, [https://doi.org/10.1090/chel/367](https://doi.org/10.1090/chel/367).
