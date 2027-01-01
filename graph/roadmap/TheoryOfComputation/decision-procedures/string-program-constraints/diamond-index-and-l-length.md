# Diamond index and l-length of a replaceAll dependency graph

The diamond index of the dependency graph of a replaceAll-only formula is the length of a longest chain of diamonds, pairs of internally disjoint paths, each reachable from the one before, and its l-length is the largest number of l-edges on one of its paths.

Let $C$ be a replaceAll-only formula of [straight-line replaceAll constraints](straight-line-replaceall-constraints.md) whose patterns are regular expressions, so that it may be in the single-letter, constant-string or regular-expression case, and let $G_C$ be its dependency graph as defined there: the vertices are the variables of $C$, and each conjunct $x_i = \mathrm{replaceAll}(z, e_i, z')$ gives an l-edge from $x_i$ to the subject $z$ and an r-edge from $x_i$ to the replacement $z'$, two distinct edges even when $z = z'$. A *path* from $v_0$ to $v_n$ is a sequence $v_0 e_1 v_1 \cdots e_n v_n$ with each $e_j$ an edge from $v_{j-1}$ to $v_j$; $v'$ is *reachable* from $v$ if there is a path from $v$ to $v'$.

- A *diamond* $\Delta$ in $G_C$ is a pair of distinct paths from a vertex $z$ to a vertex $z'$ that share no vertex other than $z$ and $z'$ (both are simple, as is every path in the acyclic graph $G_C$); $z$ is its *source* and $z'$ its *destination*. Since $G_C$ is acyclic, the only path from a vertex to itself has no edges, so $z' \neq z$.
- A diamond $\Delta_2$ with source $z_2$ is *reachable* from a diamond $\Delta_1$ with destination $z_1'$ if $z_2 = z_1'$ or $z_2$ is reachable from $z_1'$.
- The *diamond index* $\mathrm{Idx}(G_C)$ is the maximum length $n$ of a sequence $\Delta_1 \cdots \Delta_n$ of diamonds in $G_C$ such that $\Delta_{i+1}$ is reachable from $\Delta_i$ for each $i < n$; the empty sequence counts, so $\mathrm{Idx}(G_C) = 0$ when $G_C$ has no diamond.
- The *l-length* of a path is the number of l-edges on it, and the *l-length* $\mathrm{Len}(G_C)$ of $G_C$ is the maximum l-length of its paths, $0$ when $G_C$ has no edges.

## Depends on

- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above.

- The number of paths can be exponential in the diamond index. In Example 4.6 (Section 4, Figure 1) each of $x_1, x_2, x_3$ has an l-edge and an r-edge to the next of $x_2, x_3, y_1$; this graph has diamond index $3$ and $2^3 = 8$ paths from $x_1$ to $y_1$. With $n$ such diamonds in a row the diamond index is $n$ and there are $2^n$ paths.
- Proposition 4.5 (Section 4) bounds the number of paths between two distinct vertices by $(|V| \cdot |E_C|)^{O(\mathrm{Idx}(G_C))}$, where $V$ is the set of vertices and $E_C$ the set of edges of $G_C$. The source gives no proof of it.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 2, "Graph-Theoretical Notation" (paths and reachability), Definition 4.3 and the note after it (the dependency graph is a DAG), Definition 4.4, and, for the remarks, Proposition 4.5 and Example 4.6 with Figure 1.
