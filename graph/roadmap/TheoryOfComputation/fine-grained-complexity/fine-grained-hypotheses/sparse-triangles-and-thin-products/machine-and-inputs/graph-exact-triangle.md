# Undirected Exact Triangle on the restricted word RAM

Let $n,\kappa\in\mathbb N$. Use the adjacency and weight input for a simple
undirected graph $G$ on $n$ vertices: after $n$ come the adjacency matrix $A$
and a symmetric integer weight matrix $W$, with zero for nonedges and the
absolute input bound $n^\kappa$ on both matrices. Here $A$ is the zero-one
matrix of $G$: it is symmetric with zero diagonal, and $A_{uv}=1$ exactly
when $u$ and $v$ are adjacent.

Accept exactly when some three vertices $u,v,z$ satisfy

$$
A_{uv}=A_{vz}=A_{zu}=1,\qquad W_{uv}+W_{vz}+W_{zu}=0.
$$

A zero-weight edge qualifies for the adjacency test; a missing edge does not.
The vertices must be distinct, so inputs with fewer than three vertices are
rejected.

## Depends on

- [Restricted integer word RAM](restricted-integer-word-ram.md)
- [Adjacency and weight matrices](weighted-graph-input.md)

## Sources

- ATLAS, *Integer problems on the restricted word RAM*, paragraph 1, revision `98eed09c7e59`.
- Adjacency convention: Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Combinatorics/SimpleGraph/AdjMatrix.lean`, `SimpleGraph.adjMatrix` and `SimpleGraph.adjMatrix_apply`, lines 231–243.
- Exact Triangle: Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), unrefereed preprint (2026), §3.2 (not read; unverified).
- Graph variant and layout: anthropics/formal-math at `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, [`GraphExactTriangle`, `3sum-apsp/PaperStatements.lean`, lines 3561–3617](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3561-L3617) (not read; unverified).
