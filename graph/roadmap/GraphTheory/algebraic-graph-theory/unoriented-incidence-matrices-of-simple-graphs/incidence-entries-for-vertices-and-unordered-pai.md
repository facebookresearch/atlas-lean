# Incidence entries for vertices and unordered pairs

For a simple graph $G$ on $V$, the unoriented incidence matrix has rows indexed by vertices and columns indexed by all unordered pairs of vertices, allowing repetitions. The entry is one when the pair is an edge of $G$ incident to the row vertex, and zero otherwise. Mathlib assumes decidable vertex equality and adjacency, and coefficients with designated zero and one; no arithmetic operations or finiteness are needed. Nonedge and repeated-vertex columns are zero. If $V$ is empty the matrix has no entries.

Source: Mathlib, [`SimpleGraph.incMatrix`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/IncMatrix.lean#L57 "SimpleGraph.incMatrix").
