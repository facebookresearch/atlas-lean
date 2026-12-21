# Perfect labelings are exactly the cycle-consistent root labels

On a finite connected constraint graph choose a root, a finite label alphabet, and one
bijection per oriented edge mapping the tail label to the head label. For each vertex
choose a transport permutation from the root, identity at the root. Assume the edges on
which these transports agree identically connect every vertex to the root (for example,
use transports along a spanning tree). Then evaluation at the root bijects the perfect
labelings with the labels fixed by every edge residual: transport to its tail, traverse
its bijection, and transport back from its head. Counting those labels gives the exact
number of perfect solutions, including zero; the graph may have loops or parallel edges.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 7.27, p. 200, defines bijective constraints and asks for a polynomial-time exact-satisfiability algorithm. The root-transport consistency equivalence and count of perfect labelings on the stated connected graph are proved here.
