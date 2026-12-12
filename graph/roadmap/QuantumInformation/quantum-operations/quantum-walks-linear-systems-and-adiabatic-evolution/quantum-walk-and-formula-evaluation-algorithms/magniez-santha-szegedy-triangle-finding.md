# Magniez–Santha–Szegedy: quantum walk algorithm for triangle finding

Nesting a quantum walk on a Johnson graph inside amplitude amplification, Magniez, Santha and Szegedy find a triangle in an $n$-vertex graph, given by its adjacency matrix, with $\tilde O(n^{13/10})$ quantum queries, below the $O(n^{3/2})$ of Grover search over edges.

**Theorem (Magniez–Santha–Szegedy, 2005/2007).** There is a quantum algorithm which, given oracle access to the adjacency matrix of a simple undirected graph $G$ on $n$ vertices, finds a triangle in $G$ if one exists (and otherwise reports that none exists) with probability at least $2/3$, using $\tilde O(n^{13/10})$ queries, where $\tilde O$ hides factors polylogarithmic in $n$. The algorithm uses $\tilde O(n^{13/10})$ queries even though its time complexity is larger.

## Expansion

The algorithm runs a quantum walk on the Johnson graph of $k$-subsets of vertices (with $k = n^{3/5}$), maintaining the edges of $G$ within the current subset as data; its marked states are subsets that contain an edge of a triangle, and the third vertex is searched for with an inner walk for graph collision. Ambainis' quantum walk for element distinctness, the predecessor this proof uses, bounds the cost by setup, update and checking costs, and combining the levels gives the exponent $13/10$. The Szegedy and Magniez–Nayak–Roland–Santha walk-search frameworks give alternative formulations of this step but are not needed for it.

Key unstated prerequisites needed before this node is ready for formalization:

- Ambainis' quantum walk search on Johnson graphs with data, and its cost accounting into setup, update and checking.
- The graph-collision subroutine and its query complexity.
- Amplitude amplification with error reduction for nested subroutines.

## Depends on

- [Query algorithm](../../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/query-algorithm.md)

## Proof depends on

- [Query algorithm](../../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/query-algorithm.md)
- [Amplitude amplification](../../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)
- [Grover's algorithm as a query algorithm with $t$ marked items](../../../../ComputerScience/quantum-algorithms/grover-s-algorithm/remaining-clauses-of-grover-as-a-unitary-query-algorithm-wit.md)

## Sources

- F. Magniez, M. Santha and M. Szegedy, “Quantum Algorithms for the Triangle Problem”, *SIAM Journal on Computing* 37(2) (2007), 413–424, [doi:10.1137/050643684](https://doi.org/10.1137/050643684) (the theorem that a triangle can be found with $\tilde O(n^{13/10})$ queries, stated in the introduction, with the nested walk and graph-collision subroutine in the body).
