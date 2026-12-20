# Unoriented incidence matrices of simple graphs

For a simple graph $G$ on $V$, the unoriented incidence matrix has rows indexed by vertices and columns indexed by all unordered pairs of vertices, allowing repetitions. The entry is one when the pair is an edge of $G$ incident to the row vertex, and zero otherwise. Mathlib assumes decidable vertex equality and adjacency, and coefficients with designated zero and one; no arithmetic operations or finiteness are needed. Nonedge and repeated-vertex columns are zero. If $V$ is empty the matrix has no entries.

## Idea

Unlike an oriented incidence matrix, this construction chooses no direction or sign. Each edge has a one at each endpoint, while the extra zero columns keep the column index type the same when the graph changes.

## Statements

- [Incidence entries for vertices and unordered pairs](incidence-entries-for-vertices-and-unordered-pai.md)
