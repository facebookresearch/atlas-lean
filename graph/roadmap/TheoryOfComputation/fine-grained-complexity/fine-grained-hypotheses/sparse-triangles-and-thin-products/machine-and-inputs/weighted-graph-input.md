# Adjacency and weight matrices on the restricted word RAM

Let $n,\kappa\in\mathbb N$. Cell $0$ holds $n$. Next come the entire adjacency
matrix $A$ of a graph on $n$ vertices and then its integer weight matrix $W$.
Both are $n\times n$. The input bound $n^\kappa$ applies to the absolute
values of all entries of both matrices. For $n=0$ both matrices are empty.

**Indexing convention for this definition.** Number the vertices from $0$ to
$n-1$ and store each matrix by rows, with the source vertex first. For
$0\le u,v<n$, cell $1+nu+v$ holds $A_{uv}$ and cell $1+n^2+nu+v$ holds
$W_{uv}$. The bit $A_{uv}$ is $1$ for an edge from $u$ to $v$ and $0$
otherwise. An absent edge must have $W_{uv}=0$.

Read the two entries at an ordered pair together. In the extended-integer
matrix used for walks, the entry is

$$
w_{uv}=\begin{cases}
W_{uv} & \text{if } A_{uv}=1,\\
+\infty & \text{if } A_{uv}=0.
\end{cases}
$$

Thus $(0,0)$ encodes absence and $(1,0)$ encodes an edge of weight zero.
Infinity is not an input word.

## Depends on

- [Restricted integer word RAM](restricted-integer-word-ram.md)
- [Row-major packing of a square matrix](../../../../../ComputerScience/cryptography/privacy-preserving-machine-learning/row-major.md)
- [Adjacency matrix](../../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/adjacency-matrix/adjacency-matrix.md)

## Sources

- ATLAS, *Integer problems on the restricted word RAM*, paragraphs 1–2, revision `98eed09c7e59`.
- Matrix conventions: [Boolean matrix entries and edge queries](../../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/adjacency-matrix/equiv-matrix-apply.md) and [finite-weight steps](../../../../../ComputerScience/graph-algorithms/shortest-paths/floyd-warshall-algorithm/is-weighted-path.md).
- Related graph problems (the indexing convention above is local to this definition): anthropics/formal-math at `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, [`GraphExactTriangle`, `3sum-apsp/PaperStatements.lean`, lines 3561–3617](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3561-L3617) (not read; unverified) and [`APSP`, `3sum-apsp/EndStatement.lean`, lines 69–137](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L69-L137) (not read; unverified).
