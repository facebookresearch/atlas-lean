# The Ruzsa–Szemerédi triangle count

For a finite vertex type $V$ with decidable equality, the Ruzsa–Szemerédi number in Mathlib is the largest number of triangles attained by a simple graph on $V$ in which every edge belongs to exactly one triangle. Triangles are counted as unordered three-element sets, not as oriented cycles or as edges. The search is bounded above by the number of three-element subsets of $V$ and includes zero, witnessed by the edgeless graph. If $V$ has fewer than three vertices the number is zero.

## Idea

In each candidate graph the triangles partition the edge set into triples of edges. Thus maximizing edges or triangles gives the same extremizers, but the numerical edge maximum is three times the triangle maximum used here.

## Statements

- [Maximum number of triangles in a locally linear graph](maximum-number-of-triangles-in-a-locally-linear.md)
