# Totally unimodular systems have integral vertices

If $A$ is a totally unimodular matrix and $b$ is integral, then every vertex of $\{x : Ax \le b\}$ is integral, and any finite optimum of a linear program over it is attained at an integral point. If moreover $c$ is integral and $\max\{c^{\mathsf T}x : Ax \le b\}$ is finite, then both sides of the duality equation $\max\{c^{\mathsf T}x : Ax \le b\} = \min\{y^{\mathsf T}b : y \ge 0, y^{\mathsf T}A = c^{\mathsf T}\}$ have integral optimal solutions. Since appending $-I$ preserves total unimodularity, this covers $\{x : Ax \le b, x \ge 0\}$. Not every optimal solution need be integral. The incidence matrix of a directed graph (a loop gives a zero column) is totally unimodular, and a loopless undirected graph is bipartite if and only if its unsigned incidence matrix is totally unimodular.

## Expansion

- Prove that for every $n \times n$ matrix $A$ over a commutative ring $R$ and every vector $b \in R^n$, $A \cdot \operatorname{cramer}(A, b) = (\det A)\, b$ (The mathlib Community, 2026, `Matrix.mulVec_cramer`).
- Prove that the vertices of a polyhedron $P = \{x \in \mathbb{R}^n \mid Ax \le b\}$ are the points $z \in P$ whose tight rows $A_z$ have rank $n$ (Schrijver, 2017, Section 2.2, Theorem 2.2, p. 26).
- Prove that if $A$ is a totally unimodular $m \times n$ matrix and $b \in \mathbb{Z}^m$, then every nonsingular $n \times n$ submatrix $A'$ of $A$ satisfies $|\det A'| = 1$ and $(A')^{-1} b' \in \mathbb{Z}^n$ (Schrijver, 2017, Section 8.2, Theorem 8.1, p. 134).
- Prove that appending $-I$ and $I$ to a totally unimodular matrix $A$ preserves total unimodularity (stated without proof in Schrijver, 2017, Section 8.2, Corollary 8.1a, p. 135).
- Prove that if $A$ is totally unimodular, then stacking $-I$, $A^{\mathsf T}$, and $-A^{\mathsf T}$ produces a totally unimodular matrix (stated without proof in Schrijver, 2017, Section 8.2, Corollary 8.1b, p. 135).
- Prove that an odd-cycle incidence submatrix of an undirected graph has determinant $\pm 2$ (stated without proof in Schrijver, 2017, Section 8.3, Theorem 8.3, p. 139).

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §8.2, Theorem 8.1 and Corollaries 8.1a–8.1b
- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §8.3, Theorem 8.3, and §8.4, Theorem 8.4
- The mathlib Community (2026), [`Matrix.mulVec_cramer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Adjugate.lean#L283 "Matrix.mulVec_cramer").
